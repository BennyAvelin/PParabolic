/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Regularity.Continuity.ReceiverLocalWeakSupersolution
import Mathlib.Tactic
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
import PParabolic.Regularity.Singular.Lower.PastRepresentative
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section

open Set MeasureTheory Filter
open Wiener.LocalEnergy Wiener.LocalEnergy.Weak Wiener.LocalEnergy.Degenerate
open scoped ENNReal Topology ContDiff

namespace Wiener.Resolutivity.Regularity

private theorem exists_dr63_compact_test {n : ℕ}
    (p N κ S H : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H)
    {U : Set (PParabolic.Space n × ℝ)} (_hU : IsOpen U)
    (D : Set (PParabolic.Space n))
    (hUbox : D ×ˢ Ioo 0 H ⊆ U)
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (D ×ˢ Ioo 0
        (Real.log (1+κ*(p-2)*N^(p-2)*(H-S))/(κ*(p-2))))) :
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, ψ.val z = if S < z.2 then
        N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(z.2-S))/(κ*(p-2)))) *
          φ.val (z.1,Real.log (1+κ*(p-2)*N^(p-2)*(z.2-S))/(κ*(p-2))) else 0) ∧
      tsupport ψ.val ⊆ D ×ˢ Ioo S H ∧
      (∀ z, S < z.2 →
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z =
          fderiv ℝ (fun y : PParabolic.Space n × ℝ =>
            (N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2))))) *
              φ.val (y.1,Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2)))) z (0,1) ∧
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z =
          PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ (fun y : PParabolic.Space n × ℝ =>
            (N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2))))) *
              φ.val (y.1,Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2)))) z
                (PParabolic.FunctionSpaces.Internal.basisVec i,0))) := by
  let α := κ*(p-2)
  let β := N^(p-2)
  let Θ := fun t : ℝ => Real.log (1+α*β*t)/α
  let q := fun s : ℝ => (Real.exp (α*s)-1)/(α*β)
  let L := H-S
  let b := Θ L
  let UV := D ×ˢ Ioo 0 b
  have hα : 0 < α := by dsimp [α]; exact mul_pos hκ (by linarith)
  have hβ : 0 < β := by dsimp [β]; exact Real.rpow_pos_of_pos hN _
  have hL : 0 < L := by dsimp [L]; linarith
  have hclock := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p N κ hp hN hκ
  have himageClock := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_interval_image p N κ L hp hN hκ hL
  have hb : 0 < b := by simpa [b, Θ, L, α, β] using himageClock.1
  have hqimage : q '' Ioo 0 b = Ioo 0 L := by
    simpa [q, b, Θ, L, α, β] using himageClock.2.1
  have hqTheta (t : ℝ) (ht : 0 < t) : q (Θ t) = t := by
    simpa [q, Θ, α, β] using hclock.2 t ht
  have hThetaq (s : ℝ) : Θ (q s) = s := by
    simpa [q, Θ, α, β] using (hclock.1 s).2.1
  have hUVU : D ×ˢ Ioo S H ⊆ U := by
    intro z hz
    exact hUbox ⟨hz.1, ⟨lt_trans hS hz.2.1, hz.2.2⟩⟩
  let K := tsupport φ.val
  have hK : IsCompact K := φ.property.2.1
  have hKUV : K ⊆ UV := φ.property.2.2
  let toSource : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,S+q z.2)
  let Ksource := toSource '' K
  have htoSource : Continuous toSource := by fun_prop
  have hKsource : IsCompact Ksource := hK.image htoSource
  have hKsourceUV : Ksource ⊆ D ×ˢ Ioo S H := by
    rintro z ⟨y,hy,rfl⟩
    have hyUV := hKUV hy
    have hqy : q y.2 ∈ Ioo 0 L := by
      exact hqimage ▸ ⟨y.2, hyUV.2, rfl⟩
    refine ⟨hyUV.1, ?_⟩
    constructor <;> linarith [hqy.1, hqy.2]
  have hKsourceU : Ksource ⊆ U := hKsourceUV.trans hUVU
  let Ktime := Prod.snd '' Ksource
  have hKtime : IsCompact Ktime := hKsource.image continuous_snd
  have hKtimeS : Ktime ⊆ Ioi S := by
    rintro t ⟨z,hz,rfl⟩
    exact (hKsourceUV hz).2.1
  obtain ⟨χ,hχsmooth,hχcompact,hχsupport,_hχrange,hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKtime isOpen_Ioi hKtimeS
  have hχone' : ∀ t ∈ Ktime, χ t = 1 := hχone.self_of_nhdsSet
  let St : Set (PParabolic.Space n × ℝ) := Set.univ ×ˢ Ioi S
  have hArg0Cont : ContDiff ℝ ∞ (fun t : ℝ => 1+α*β*t) := by fun_prop
  have hTheta0 : ContDiffOn ℝ ∞ Θ (Ioi 0) := by
    have hlog : ContDiffOn ℝ ∞ (fun t : ℝ => Real.log (1+α*β*t)) (Ioi 0) :=
      hArg0Cont.contDiffOn.log (fun t ht => by
        have : 0 < α*β*t := mul_pos (mul_pos hα hβ) ht
        linarith)
    simpa [Θ] using hlog.div_const α
  have hshift : ContDiff ℝ ∞ (fun t : ℝ => t-S) := by fun_prop
  have hThetaTime : ContDiffOn ℝ ∞ (fun t : ℝ => Θ (t-S)) (Ioi S) :=
    hTheta0.comp hshift.contDiffOn (by intro t ht; change S < t at ht; change 0 < t-S; linarith)
  have hthetaProd : ContDiffOn ℝ ∞ (fun z : PParabolic.Space n × ℝ => Θ (z.2-S)) St :=
    hThetaTime.comp contDiffOn_snd (by intro z hz; exact hz.2)
  have hF : ContDiffOn ℝ ∞
      (fun z : PParabolic.Space n × ℝ => (z.1,Θ (z.2-S))) St :=
    contDiffOn_fst.prodMk hthetaProd
  have hPhiComp : ContDiffOn ℝ ∞
      (fun z : PParabolic.Space n × ℝ => φ.val (z.1,Θ (z.2-S))) St :=
    φ.property.1.contDiffOn.comp hF (fun _ _ => Set.mem_univ _)
  have hAmpScalar : ContDiff ℝ ∞ (fun s : ℝ => N⁻¹*Real.exp (κ*s)) := by fun_prop
  have hAmpTime : ContDiffOn ℝ ∞
      (fun t : ℝ => N⁻¹*Real.exp (κ*Θ (t-S))) (Ioi S) := by
    change ContDiffOn ℝ ∞
      ((fun s : ℝ => N⁻¹*Real.exp (κ*s)) ∘ fun t : ℝ => Θ (t-S)) (Ioi S)
    exact hAmpScalar.comp_contDiffOn hThetaTime
  have hAmpProd : ContDiffOn ℝ ∞
      (fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*Θ (z.2-S))) St :=
    hAmpTime.comp contDiffOn_snd (by intro z hz; exact hz.2)
  let body : PParabolic.Space n × ℝ → ℝ := fun z =>
    (N⁻¹*Real.exp (κ*Θ (z.2-S)))*φ.val (z.1,Θ (z.2-S))
  have hbody : ContDiffOn ℝ ∞ body St := by
    change ContDiffOn ℝ ∞
      (fun z : PParabolic.Space n × ℝ =>
        (N⁻¹*Real.exp (κ*Θ (z.2-S)))*φ.val (z.1,Θ (z.2-S))) St
    exact hAmpProd.mul hPhiComp
  let χlift : PParabolic.Space n × ℝ → ℝ := fun z => χ z.2
  have hχlift : ContDiff ℝ ∞ χlift := hχsmooth.snd'
  have hχliftSupport : tsupport χlift ⊆ St := by
    have hpre : tsupport χlift ⊆ (fun z : PParabolic.Space n × ℝ => z.2) ⁻¹' tsupport χ :=
      tsupport_comp_subset_preimage χ
        (continuous_snd : Continuous (fun z : PParabolic.Space n × ℝ => z.2))
    change tsupport (χ ∘ Prod.snd) ⊆ Set.univ ×ˢ Ioi S
    intro z hz
    exact ⟨Set.mem_univ _, hχsupport (hpre hz)⟩
  let ψfun : PParabolic.Space n × ℝ → ℝ := fun z => χlift z * body z
  have hψsmooth : ContDiff ℝ ∞ ψfun := by
    simpa only [ψfun, χlift] using
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_mul_of_supported_factor_all (S := St) (isOpen_univ.prod isOpen_Ioi)
        hbody hχlift hχliftSupport
  have hsupport : Function.support ψfun ⊆ Ksource := by
    intro z hz
    by_contra hnot
    apply hz
    by_cases ht : S < z.2
    · by_cases hzero : φ.val (z.1,Θ (z.2-S)) = 0
      · simp [ψfun, χlift, body, hzero]
      · have hmemK : (z.1,Θ (z.2-S)) ∈ K := subset_tsupport _ hzero
        have hqt := hqTheta (z.2-S) (by linarith)
        have hzsource : z ∈ Ksource := by
          refine ⟨(z.1,Θ (z.2-S)),hmemK,?_⟩
          apply Prod.ext
          · rfl
          · dsimp [toSource]
            rw [hqt]
            ring
        exact False.elim (hnot hzsource)
    · have htχ : z.2 ∉ tsupport χ := by
        intro hmem
        exact (not_lt_of_ge (le_of_not_gt ht)) (hχsupport hmem)
      have hχz : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport htχ
      simp [ψfun, χlift, hχz]
  have htsupport : tsupport ψfun ⊆ Ksource :=
    hKsource.isClosed.closure_subset_iff.mpr hsupport
  have hψcompact : HasCompactSupport ψfun :=
    hKsource.of_isClosed_subset (isClosed_tsupport ψfun) htsupport
  have hψU : tsupport ψfun ⊆ U := htsupport.trans hKsourceU
  have hψmem : ψfun ∈ PParabolic.Analysis.smoothTestSubmodule U := by
    change ContDiff ℝ ∞ ψfun ∧ HasCompactSupport ψfun ∧ tsupport ψfun ⊆ U
    exact ⟨hψsmooth,hψcompact,hψU⟩
  have hformula (z : PParabolic.Space n × ℝ) : ψfun z = if S < z.2 then
      N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(z.2-S))/(κ*(p-2)))) *
        φ.val (z.1,Real.log (1+κ*(p-2)*N^(p-2)*(z.2-S))/(κ*(p-2))) else 0 := by
    by_cases ht : S < z.2
    · by_cases hzero : φ.val
        (z.1,Real.log (1+α*β*(z.2-S))/α) = 0
      · simp [ψfun, χlift, body, Θ, α, β, ht, hzero]
      · have hmemK : (z.1,Θ (z.2-S)) ∈ K := by
          apply subset_tsupport
          simpa [Θ, α, β] using hzero
        have hzKtime : z.2 ∈ Ktime := by
          refine ⟨(z.1,S+q (Θ (z.2-S))),?_,?_⟩
          · exact ⟨(z.1,Θ (z.2-S)),hmemK,rfl⟩
          · change S+q (Θ (z.2-S)) = z.2
            rw [hqTheta (z.2-S) (by linarith)]
            ring
        simp only [if_pos ht]
        simp only [ψfun, χlift, body, Θ, α, β]
        rw [hχone' z.2 hzKtime]
        simp
    · have htχ : z.2 ∉ tsupport χ := by
        intro hmem
        exact (not_lt_of_ge (le_of_not_gt ht)) (hχsupport hmem)
      have hχz : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport htχ
      simp only [if_neg ht]
      simp [ψfun, χlift, body, hχz]
  refine ⟨⟨ψfun,hψmem⟩,hformula,?_,?_⟩
  · exact htsupport.trans hKsourceUV
  · intro z hz
    let bodyRaw : PParabolic.Space n × ℝ → ℝ := fun y =>
      (N⁻¹*Real.exp (κ*(Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2))))) *
        φ.val (y.1,Real.log (1+κ*(p-2)*N^(p-2)*(y.2-S))/(κ*(p-2)))
    have hbodyEq : body = bodyRaw := by
      funext y
      simp [body, bodyRaw, Θ, α, β]
    have hzSt : z ∈ St := ⟨Set.mem_univ _,hz⟩
    have hbodyAt : ContDiffWithinAt ℝ ∞ bodyRaw St z := by
      simpa [hbodyEq] using hbody z hzSt
    have hbodyDiff : DifferentiableAt ℝ bodyRaw z :=
      (hbodyAt.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds hzSt)).differentiableAt
        (by simp)
    have hevent : ψfun =ᶠ[𝓝 z] bodyRaw := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds
        hzSt] with y hy
      have hys : S < y.2 := hy.2
      simpa [bodyRaw, body, Θ, α, β, hys] using hformula y
    have hfd : HasFDerivAt ψfun (fderiv ℝ bodyRaw z) z :=
      hbodyDiff.hasFDerivAt.congr_of_eventuallyEq hevent
    constructor
    · simpa only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using congrArg (fun f : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => f (0,1)) hfd.fderiv
    · apply congrArg PParabolic.HilbertVec.ofVec
      funext i
      simpa only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient] using congrArg
        (fun f : (PParabolic.Space n × ℝ) →L[ℝ] ℝ => f (PParabolic.FunctionSpaces.Internal.basisVec i,0)) hfd.fderiv


private theorem dr63_transport_local_energy {n : ℕ}
    (p : PParabolic.Exponent) (N κ S H : ℝ) (hp : 2 < p.val) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)}
    (D : Set (PParabolic.Space n)) (hUbox : D ×ˢ Ioo 0 H ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo 0 (Θ (H-S))) V GV := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
  let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
  let f := fun s : ℝ => S+q s
  let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
  let UV := D ×ˢ Ioo 0 (Θ (H-S))
  have hCU : D ×ˢ Ioo S H ⊆ U := by
    intro z hz
    exact hUbox ⟨hz.1,⟨hS.trans hz.2.1,hz.2.2⟩⟩
  have hm : volume.restrict (D ×ˢ Ioo S H) ≤ volume.restrict U :=
    Measure.restrict_mono hCU le_rfl
  have hq := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_cylinder_quasiMeasurePreserving p.val N κ S H
    hp hN hκ hSH (D)
  have ham : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => a z.2) (volume.restrict UV) :=
    (by fun_prop : Continuous (fun z : PParabolic.Space n × ℝ => a z.2)).aestronglyMeasurable
  refine ⟨ham.mul ((hu.1.mono_measure hm).comp_quasiMeasurePreserving hq),
    ham.smul ((hu.2.1.mono_measure hm).comp_quasiMeasurePreserving hq),?_⟩
  intro D hD hDc l r hlr hbox
  have hfder (s : ℝ) : HasDerivAt f (N^(2-p.val)*Real.exp (κ*(p.val-2)*s)) s :=
    ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p.val N κ hp hN hκ).1 s).1.const_add S
  have hfmono : StrictMono f := strictMono_of_deriv_pos fun s => by
    rw [(hfder s).deriv]
    exact mul_pos (Real.rpow_pos_of_pos hN _) (Real.exp_pos _)
  have hf0 : f 0 = S := by simp [f,q]
  have hftop : f (Θ (H-S)) = H := by
    have hqt : q (Θ (H-S)) = H-S :=
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p.val N κ hp hN hκ).2 (H-S) (sub_pos.mpr hSH)
    change S+q (Θ (H-S)) = H
    rw [hqt]
    ring
  have hsource : closure D ×ˢ Icc (f l) (f r) ⊆ U := by
    intro z hz
    have hlo : (z.1,l) ∈ UV := hbox ⟨hz.1,⟨le_rfl,hlr.le⟩⟩
    have hhi : (z.1,r) ∈ UV := hbox ⟨hz.1,⟨hlr.le,le_rfl⟩⟩
    have hfl : S < f l := by simpa only [hf0] using hfmono hlo.2.1
    have hfr : f r < H := by simpa only [hftop] using hfmono hhi.2.2
    exact hUbox ⟨hlo.1,⟨hS.trans (hfl.trans_le hz.2.1),hz.2.2.trans_lt hfr⟩⟩
  have he := hu.2.2 D hD hDc (f l) (f r) (hfmono hlr) hsource
  have hev : MemLp u p.q (volume.restrict (D ×ˢ Ioo (f l) (f r))) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using he.value_memLp
  have heg : MemLp G p.q (volume.restrict (D ×ˢ Ioo (f l) (f r))) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using he.gradient_memLp
  refine ⟨?_,?_,?_⟩
  · simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod,smul_eq_mul] using
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_memLp p.val N κ S l r hp hN hκ D hD.measurableSet p.q u hev
  · simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_memLp p.val N κ S l r hp hN hκ D hD.measurableSet p.q G heg
  · have ht := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_time_quasiMeasurePreserving p.val N κ S l r hp hN hκ
    have hw := QuasiMeasurePreserving.ae ht he.weakGradient
    filter_upwards [hw] with s hs
    exact PParabolic.FunctionSpaces.Internal.weakGradient_smul (a s) hs

private theorem exists_dr63_test_derivatives {n : ℕ}
    (p N κ S H : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (D : Set (PParabolic.Space n)) (hUbox : D ×ˢ Ioo 0 H ⊆ U)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo 0
      (Real.log (1+κ*(p-2)*N^(p-2)*(H-S))/(κ*(p-2))))) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
    let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, ψ.val z = if S < z.2 then a (Θ (z.2-S))*φ.val (z.1,Θ (z.2-S)) else 0) ∧
      tsupport ψ.val ⊆ D ×ˢ Ioo S H ∧
      (∀ x s, 0 < s →
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (x,S+q s) =
          (a s/J s)*(κ*φ.val (x,s)+PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,s)) ∧
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (x,S+q s) =
          a s • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,s)) := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
  let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
  let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
  let J := fun s : ℝ => N^(2-p)*Real.exp (κ*(p-2)*s)
  obtain ⟨ψ,hformula,hsupport,htransfer⟩ :=
    exists_dr63_compact_test p N κ S H hp hN hκ hS hSH hU D hUbox φ
  refine ⟨ψ,hformula,hsupport,?_⟩
  intro x s hs
  have hα : 0 < κ*(p-2) := mul_pos hκ (sub_pos.mpr hp)
  have hqs : 0 < q s := by
    dsimp [q]
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα hs)))
      (mul_pos hα (Real.rpow_pos_of_pos hN _))
  have ht : S < (x,S+q s).2 := by dsimp; linarith only [hqs]
  have htr := htransfer (x,S+q s) ht
  have hbody := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_body_derivatives p N κ S hp hN hκ
    φ.val φ.property.1 x s
  constructor
  · exact htr.1.trans hbody.1
  · rw [htr.2]
    apply PiLp.ext
    intro i
    change fderiv ℝ _ (x,S+q s) (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
      a s*fderiv ℝ φ.val (x,s) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
    exact hbody.2 i

private theorem exists_dr63_pointwise_balance {n : ℕ}
    (p : PParabolic.Exponent) (N κ S H : ℝ) (hp : 2 < p.val) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (D : Set (PParabolic.Space n)) (hUbox : D ×ˢ Ioo 0 H ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo 0
      (Real.log (1+κ*(p.val-2)*N^(p.val-2)*(H-S))/(κ*(p.val-2))))) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
    let J := fun s : ℝ => N^(2-p.val)*Real.exp (κ*(p.val-2)*s)
    let V := fun z : PParabolic.Space n × ℝ => a z.2*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => a z.2 • G (z.1,S+q z.2)
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, ψ.val z = if S < z.2 then a (Θ (z.2-S))*φ.val (z.1,Θ (z.2-S)) else 0) ∧
      tsupport ψ.val ⊆ D ×ˢ Ioo S H ∧
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val) (volume.restrict U) ∧
      ((∀ z, 0 ≤ φ.val z) → (∀ z, 0 ≤ ψ.val z) ∧
        0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U) ∧
      (∀ x s, 0 < s → PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val (x,s) =
        J s*PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val (x,S+q s) + κ*V (x,s)*φ.val (x,s)) := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
  let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
  let a := fun s : ℝ => N⁻¹*Real.exp (κ*s)
  let J := fun s : ℝ => N^(2-p.val)*Real.exp (κ*(p.val-2)*s)
  obtain ⟨ψ,hformula,hsupport,hderivs⟩ := exists_dr63_test_derivatives
    p.val N κ S H hp hN hκ hS hSH hU D hUbox φ
  refine ⟨ψ,hformula,hsupport,?_,?_,?_⟩
  · exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen.integrable_weakIntegrand_compact_test hU hu.1
      ψ.property.1 ψ.property.2.1 ψ.property.2.1 ψ.property.2.2
  · intro hφ
    have hψ : ∀ z, 0 ≤ ψ.val z := by
      intro z
      rw [hformula z]
      split_ifs
      · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hN.le) (Real.exp_pos _).le) (hφ _)
      · exact le_rfl
    exact ⟨hψ,hu.2 ψ hψ⟩
  · intro x s hs
    have ha : 0 < a s := mul_pos (inv_pos.mpr hN) (Real.exp_pos _)
    have hclock := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_clock_identities p.val N κ hp hN hκ).1 s
    have hpower : a s * J s = a s * (a s)^(p.val-2) := by
      calc
        _ = (a s)^(p.val-1) := hclock.2.2.1
        _ = (a s)^((1 : ℝ)+(p.val-2)) := by congr 1; ring
        _ = a s * (a s)^(p.val-2) := by rw [Real.rpow_add ha,Real.rpow_one]
    have hJ : J s = (a s)^(p.val-2) := mul_left_cancel₀ ha.ne' hpower
    obtain ⟨hdt,hgrad⟩ := hderivs x s hs
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_weakIntegrand_balance_pointwise p κ (a s) (J s)
      ha hJ (u (x,S+q s)) (G (x,S+q s)) φ.val ψ.val x s (S+q s) hdt hgrad

private theorem dr63_ae_pair {n : ℕ}
    (p N κ S H : ℝ) (hp : 2 < p) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)}
    (D : Set (PParabolic.Space n)) (hUbox : D ×ˢ Ioo 0 H ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hum : AEStronglyMeasurable u (volume.restrict U))
    (hGm : AEStronglyMeasurable G (volume.restrict U))
    (hun : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p-2)*N^(p-2)*t)/(κ*(p-2))
    let q := fun s : ℝ => (Real.exp (κ*(p-2)*s)-1)/(κ*(p-2)*N^(p-2))
    let UV := D ×ˢ Ioo 0 (Θ (H-S))
    let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
    AEStronglyMeasurable V (volume.restrict UV) ∧
      AEStronglyMeasurable GV (volume.restrict UV) ∧
      (∀ᵐ z ∂volume.restrict UV, 0 ≤ V z) := by
  let C := D ×ˢ Ioo S H
  have hCU : C ⊆ U := by
    intro z hz
    exact hUbox ⟨hz.1,⟨hS.trans hz.2.1,hz.2.2⟩⟩
  have hm : volume.restrict C ≤ volume.restrict U := Measure.restrict_mono hCU le_rfl
  have hq := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_cylinder_quasiMeasurePreserving p N κ S H hp hN hκ hSH D
  have hum' := (hum.mono_measure hm).comp_quasiMeasurePreserving hq
  have hGm' := (hGm.mono_measure hm).comp_quasiMeasurePreserving hq
  have hun' := QuasiMeasurePreserving.ae hq (ae_mono hm hun)
  have ham : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2))
      (volume.restrict (D ×ˢ Ioo 0
        (Real.log (1+κ*(p-2)*N^(p-2)*(H-S))/(κ*(p-2))))) :=
    (by fun_prop : Continuous (fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2))).aestronglyMeasurable
  refine ⟨ham.mul hum',ham.smul hGm',?_⟩
  filter_upwards [hun'] with z hz
  exact mul_nonneg (mul_pos (inv_pos.mpr hN) (Real.exp_pos _)).le hz

private theorem exists_dr63_weak_balance {n : ℕ}
    (p : PParabolic.Exponent) (N κ S H : ℝ) (hp : 2 < p.val) (hN : 0 < N) (hκ : 0 < κ)
    (hS : 0 < S) (hSH : S < H) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hUbox : D ×ˢ Ioo 0 H ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hun : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z) :
    let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
    let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
    let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
    let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
    let UV := D ×ˢ Ioo 0 (Θ (H-S))
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule UV, ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ z, ψ.val z = if S < z.2 then N⁻¹*Real.exp (κ*Θ (z.2-S))*φ.val (z.1,Θ (z.2-S)) else 0) ∧
      tsupport ψ.val ⊆ D ×ˢ Ioo S H ∧
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val) (volume.restrict U) ∧
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val) (volume.restrict UV) ∧
      Integrable (fun z => V z*φ.val z) (volume.restrict UV) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z ∂volume.restrict UV) =
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U) +
          κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
      ((∀ z, 0 ≤ φ.val z) → (∀ z, 0 ≤ ψ.val z) ∧
        0 ≤ κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
        κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ≤
          ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z ∂volume.restrict UV) := by
  let Θ := fun t : ℝ => Real.log (1+κ*(p.val-2)*N^(p.val-2)*t)/(κ*(p.val-2))
  let q := fun s : ℝ => (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*N^(p.val-2))
  let J := fun s : ℝ => N^(2-p.val)*Real.exp (κ*(p.val-2)*s)
  let V := fun z : PParabolic.Space n × ℝ => N⁻¹*Real.exp (κ*z.2)*u (z.1,S+q z.2)
  let GV := fun z : PParabolic.Space n × ℝ => (N⁻¹*Real.exp (κ*z.2)) • G (z.1,S+q z.2)
  let UV := D ×ˢ Ioo 0 (Θ (H-S))
  let C := D ×ˢ Ioo S H
  have hUV : IsOpen UV := hD.prod isOpen_Ioo
  have hC : IsOpen C := hD.prod isOpen_Ioo
  have hCU : C ⊆ U := by
    intro z hz
    exact hUbox ⟨hz.1,⟨hS.trans hz.2.1,hz.2.2⟩⟩
  have henergy := dr63_transport_local_energy p N κ S H hp hN hκ hS hSH D hUbox u G hu.1
  have hnonneg := (dr63_ae_pair p.val N κ S H hp hN hκ hS hSH D
    hUbox u G hu.1.1 hu.1.2.1 hun).2.2
  dsimp only
  intro φ
  obtain ⟨ψ,hformula,hψC,hIu,hsign,hpoint⟩ := exists_dr63_pointwise_balance
    p N κ S H hp hN hκ hS hSH hU D hUbox u G hu φ
  have hIv : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val) (volume.restrict UV) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen.integrable_weakIntegrand_compact_test hUV henergy
      φ.property.1 φ.property.2.1 φ.property.2.1 φ.property.2.2
  have hIR : Integrable (fun z => V z*φ.val z) (volume.restrict UV) :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen.integrable_value_mul_test hUV henergy φ
  let F := PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val
  let B := fun z : PParabolic.Space n × ℝ => J z.2*F (z.1,S+q z.2)
  have hIweighted : Integrable B (volume.restrict UV) := by
    apply (hIv.sub (hIR.const_mul κ)).congr
    filter_upwards [ae_restrict_mem hUV.measurableSet] with z hz
    have h := hpoint z.1 z.2 hz.2.1
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z - κ*(V z*φ.val z) = B z
    dsimp only [B,F]
    linarith only [h]
  have hFC : Function.support F ⊆ C := by
    intro z hz
    by_contra hn
    have hzt : z ∉ tsupport ψ.val := fun h => hn (hψC h)
    exact hz (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G ψ.val hzt)
  have hsourceEq : (∫ z, F z ∂volume.restrict U) = ∫ z, F z ∂volume.restrict C := by
    rw [← integral_indicator hU.measurableSet,← integral_indicator hC.measurableSet]
    rw [Set.indicator_eq_self.mpr (hFC.trans hCU),Set.indicator_eq_self.mpr hFC]
  have hsourceI : Integrable F (volume.restrict C) :=
    hIu.mono_measure (Measure.restrict_mono hCU le_rfl)
  have hchange : (∫ z, F z ∂volume.restrict C) = ∫ z, B z ∂volume.restrict UV := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_cylinder_integral_change p.val N κ S (H-S) hp hN hκ
      (sub_pos.mpr hSH) (D) F
    rw [show S+(H-S)=H by ring] at h
    exact h hsourceI hIweighted
  have hbalance : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z ∂volume.restrict UV) =
      (∫ z, F z ∂volume.restrict U) + κ*(∫ z, V z*φ.val z ∂volume.restrict UV) := by
    calc
      _ = ∫ z, B z+κ*(V z*φ.val z) ∂volume.restrict UV := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hUV.measurableSet] with z hz
        have h := hpoint z.1 z.2 hz.2.1
        dsimp only [B,F]
        linarith only [h]
      _ = (∫ z, B z ∂volume.restrict UV) + κ*(∫ z, V z*φ.val z ∂volume.restrict UV) := by
        rw [integral_add hIweighted (hIR.const_mul κ),integral_const_mul]
      _ = _ := by rw [← hchange,← hsourceEq]
  refine ⟨ψ,hformula,hψC,hIu,hIv,hIR,hbalance,?_⟩
  intro hφ
  obtain ⟨hψ,hI0⟩ := hsign hφ
  have hR : 0 ≤ κ*(∫ z, V z*φ.val z ∂volume.restrict UV) := by
    apply mul_nonneg hκ.le
    apply integral_nonneg_of_ae
    filter_upwards [hnonneg] with z hz
    exact mul_nonneg hz (hφ z)
  exact ⟨hψ,hR,by linarith only [hbalance,hI0]⟩

private theorem dr63_raw_transform {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (c T : ℝ) (hc : 0 < c) (hct : c < T)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (hUbox : D ×ˢ Ioo 0 T ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hun : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z) :
    let ST := c*Real.log (T/c)
    let w : PParabolic.Space n × ℝ → ℝ := fun z =>
      Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
    let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      (Real.exp (z.2/(c*(p.val-2)))) • G (z.1,c*Real.exp (z.2/c))
    PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo 0 ST) w GW ∧
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo 0 ST), 0 ≤ w z) := by
  let κ : ℝ := 1/(c*(p.val-2))
  let Θ := fun t : ℝ =>
    Real.log (1+κ*(p.val-2)*1^(p.val-2)*t)/(κ*(p.val-2))
  let q := fun s : ℝ =>
    (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*1^(p.val-2))
  let a := fun s : ℝ => 1⁻¹*Real.exp (κ*s)
  let V : PParabolic.Space n × ℝ → ℝ := fun z => a z.2*u (z.1,c+q z.2)
  let GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => a z.2 • G (z.1,c+q z.2)
  let ST := c*Real.log (T/c)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hone : (1:ℝ)^(p.val-2)=1 := Real.one_rpow _
  have harg : 1+κ*(p.val-2)*1^(p.val-2)*(T-c)=T/c := by
    rw [hone]
    dsimp [κ]
    field_simp [hc.ne', (sub_pos.mpr hp).ne']
    ring
  have harg2 : 1+κ*(p.val-2)*1*(T-c)=T/c := by
    dsimp [κ]
    field_simp [hc.ne', (sub_pos.mpr hp).ne']
    ring
  have hTheta : Θ (T-c)=ST := by
    dsimp [Θ,ST]
    rw [hone,harg2]
    dsimp [κ]
    field_simp [hc.ne', (sub_pos.mpr hp).ne']
  have hq (s : ℝ) : q s=c*(Real.exp (s/c)-1) := by
    dsimp [q]
    rw [hone]
    have hexp : κ*(p.val-2)*s=s/c := by
      dsimp [κ]
      field_simp [hc.ne', (sub_pos.mpr hp).ne']
    rw [hexp]
    dsimp [κ]
    field_simp [hc.ne', (sub_pos.mpr hp).ne']
  have henergy := dr63_transport_local_energy p 1 κ c T hp one_pos hκ hc hct D hUbox u G hu.1
  have hbalance := exists_dr63_weak_balance p 1 κ c T hp one_pos hκ hc hct
    hU D hD hUbox u G hu hun
  have hae := dr63_ae_pair p.val 1 κ c T hp one_pos hκ hc hct D hUbox
    u G hu.1.1 hu.1.2.1 hun
  have hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo 0 (Θ (T-c))) V GV := by
    refine ⟨henergy,?_⟩
    intro φ hφ
    obtain ⟨ψ,_hformula,_hsupport,_hIu,_hIv,_hIR,hEq,hsign⟩ := hbalance φ
    obtain ⟨_hψ,hR,hRle⟩ := hsign hφ
    exact (le_trans hR hRle)
  have hnonneg : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo 0 (Θ (T-c))), 0 ≤ V z := hae.2.2
  have hqtime (s : ℝ) : c+q s=c*Real.exp (s/c) := by
    rw [hq s]
    ring
  have ha (s : ℝ) : a s=Real.exp (s/(c*(p.val-2))) := by
    dsimp [a,κ]
    rw [inv_one]
    field_simp [hc.ne', (sub_pos.mpr hp).ne']
  dsimp only
  rw [hTheta] at hraw hnonneg
  refine ⟨?_,?_⟩
  · simpa only [V,GV,hqtime,ha] using hraw
  · simpa only [V,hqtime,ha] using hnonneg

private theorem dr63_rational_fraction_parent {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ c L beta : ℝ, 0 < c ∧ c < 1 ∧ 0 < L ∧ 0 < beta ∧ beta ≤ 1/2 ∧
      ∀ (T : ℝ) (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
        c < T → IsOpen U →
        closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) T ⊆ U →
        PParabolic.IsWeakSupersolution p U u →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) T), 0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,0))
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1}) →
        (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
          (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
            |u (x,t)-u (x,0)|) < epsilon*h) →
        ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
          (volume.restrict {x : PParabolic.Space n | ∀ i, |x i| < 1})
            {x | 1 ≤ u (x,0)} →
        ∀ q : ℚ, c < (q:ℝ) → (q:ℝ) < T →
          ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) (q:ℝ)),
            ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
              volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧
                L*(c/(q:ℝ))^(1/(p.val-2)) < u (x,t)} := by
  obtain ⟨c,L,beta,hc,hc1,hL,hbeta,hbeta1,hDR72⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr72_source_parent hn p (by linarith) alpha halpha halpha1
  refine ⟨c,L,beta,hc,hc1,hL,hbeta,hbeta1,?_⟩
  intro T U u hct hU hcover hu hnon hInt htrace hdonor q hcq hqT
  let K1 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 1}
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let a : ℝ := (p.val-2)⁻¹
  let kq : ℝ := (c/(q:ℝ))^a
  have hqpos : 0 < (q:ℝ) := lt_trans hc hcq
  have ha : 0 < a := by dsimp [a]; positivity
  have hratio : 0 < c/(q:ℝ) ∧ c/(q:ℝ) < 1 := by
    constructor
    · exact div_pos hc hqpos
    · rw [div_lt_iff₀ hqpos]
      nlinarith
  have hkqpos : 0 < kq := by
    dsimp [kq]
    exact Real.rpow_pos_of_pos hratio.1 _
  have hkqle : kq ≤ 1 := by
    dsimp [kq]
    calc
      (c/(q:ℝ))^a ≤ (1:ℝ)^a :=
        Real.rpow_le_rpow hratio.1.le hratio.2.le ha.le
      _ = 1 := Real.one_rpow _
  have hpowerExponent : a*(2-p.val)= (-1:ℝ) := by
    dsimp [a]
    field_simp [(sub_pos.mpr hp).ne']
    ring
  have hkqtime : kq^(2-p.val)= (q:ℝ)/c := by
    dsimp [kq]
    calc
      ((c/(q:ℝ))^a)^(2-p.val) = (c/(q:ℝ))^(a*(2-p.val)) := by
        rw [← Real.rpow_mul hratio.1.le a (2-p.val)]
      _ = (c/(q:ℝ))^((-1:ℝ)) := by rw [hpowerExponent]
      _ = (q:ℝ)/c := by
        rw [show (-1:ℝ)=-(1:ℝ) by norm_num, Real.rpow_neg hratio.1.le, Real.rpow_one]
        field_simp [hc.ne', hqpos.ne']
  have hcoverq : closure (PParabolic.spaceTimeCylinder K16 (0:ℝ) (q:ℝ)) ⊆ U := by
    have hcl : closure (PParabolic.spaceTimeCylinder K16 (0:ℝ) (q:ℝ)) =
        closure K16 ×ˢ Icc (0:ℝ) (q:ℝ) := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hqpos.ne]
    rw [hcl]
    intro z hz
    exact hcover ⟨hz.1,⟨hz.2.1,hz.2.2.trans hqT.le⟩⟩
  have hK16q : K16 ×ˢ Ioo (0:ℝ) (q:ℝ) ⊆ K16 ×ˢ Ioo (0:ℝ) T := by
    intro z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.trans hqT⟩
  have hnonq : ∀ᵐ z ∂volume.restrict (K16 ×ˢ Ioo (0:ℝ) (q:ℝ)), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hK16q le_rfl) hnon
  have hset : {x : PParabolic.Space n | 1 ≤ u (x,0)} ⊆ {x | kq ≤ u (x,0)} := by
    intro x hx
    exact hkqle.trans hx
  have hdonorq : ENNReal.ofReal alpha * volume K1 ≤
      (volume.restrict K1) {x | kq ≤ u (x,0)} :=
    hdonor.trans (measure_mono hset)
  have hterminal : kq^(2-p.val)*(1:ℝ)^p.val*c=(q:ℝ) := by
    have hone : (1:ℝ)^p.val=1 := Real.one_rpow _
    rw [hone, mul_one, hkqtime]
    field_simp [hc.ne']
  have hterminal' : kq^(2-p.val)*c=(q:ℝ) := by
    simpa [Real.one_rpow, mul_one] using hterminal
  let Dq : Set (PParabolic.Space n) := {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 16*1}
  have hDq : Dq=K16 := by ext x; simp [Dq,K16]
  have hcoverDR : closure (PParabolic.spaceTimeCylinder Dq (0:ℝ)
      (0+kq^(2-p.val)*(1:ℝ)^p.val*c)) ⊆ U := by
    simpa [PParabolic.spaceTimeCylinder,Dq,hDq,hterminal'] using hcoverq
  have hnonDR : ∀ᵐ z ∂volume.restrict
      (Dq ×ˢ Ioo (0:ℝ) (0+kq^(2-p.val)*(1:ℝ)^p.val*c)), 0≤u z := by
    simpa [Dq,hDq,hterminal'] using hnonq
  have hIntDR : Integrable (fun x : PParabolic.Space n => u (x,0))
      (volume.restrict {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 1}) := by
    simpa [Pi.zero_apply] using hInt
  have htraceDR : ∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0<h → h<delta →
      (∫ t in Ioo (0:ℝ) (0+h), ∫ x in {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 1},
        |u (x,t)-u (x,0)|) < epsilon*h := by
    intro epsilon hepsilon
    obtain ⟨delta,hdelta,hbound⟩ := htrace epsilon hepsilon
    refine ⟨delta,hdelta,?_⟩
    intro h hh1 hhd
    simpa [Pi.zero_apply, zero_add] using hbound h hh1 hhd
  have hdonorDR : ENNReal.ofReal alpha *
      volume {x : PParabolic.Space n | ∀ i, |x i-(0:PParabolic.Space n) i| < 1} ≤
      (volume.restrict {x | ∀ i, |x i-(0:PParabolic.Space n) i| < 1})
        {x | kq ≤ u (x,0)} := by
    simpa [Pi.zero_apply] using hdonorq
  have hDR := hDR72 kq 1 (0:PParabolic.Space n) (0:ℝ) U u hkqpos zero_lt_one hu hU
    hcoverDR hnonDR hIntDR htraceDR hdonorDR
  have hfinaltime : ((c/(q:ℝ))^((p.val-2)⁻¹))^(2-p.val)*c=(q:ℝ) := by
    calc
      ((c/(q:ℝ))^((p.val-2)⁻¹))^(2-p.val)*c = kq^(2-p.val)*c := by rfl
      _ = (q:ℝ) := by rw [hkqtime]; field_simp [hc.ne']
  simpa [K1,K4,K16,Dq,hDq,hfinaltime,a,kq] using hDR


private theorem dr63_rational_to_logarithmic_fraction {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ c L beta : ℝ, 0 < c ∧ c < 1 ∧ 0 < L ∧ 0 < beta ∧ beta ≤ 1/2 ∧
      ∀ (T : ℝ) (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
        c < T → IsOpen U →
        closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) T ⊆ U →
        PParabolic.IsWeakSupersolution p U u →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) T), 0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,0))
          (volume.restrict {x | ∀ i, |x i| < 1}) →
        (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
          (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
            |u (x,t)-u (x,0)|) < epsilon*h) →
        ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
          (volume.restrict {x | ∀ i, |x i| < 1}) {x | 1 ≤ u (x,0)} →
        let a : ℝ := 1/(p.val-2)
        let ST : ℝ := c*Real.log (T/c)
        let L0 : ℝ := L*(2:ℝ)^(-a)
        let w : PParabolic.Space n × ℝ → ℝ := fun z =>
          Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
        (∀ q : ℚ, c < (q:ℝ) → (q:ℝ) < T →
          ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) (q:ℝ)),
            ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
              volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧
                L*(c/(q:ℝ))^(1/(p.val-2)) < u (x,t)}) ∧
        let P : ℝ → Prop := fun t =>
          ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
            volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧
              L*(c/(2*t))^(1/(p.val-2)) < u (x,t)}
        (∀ᵐ t ∂volume, ∀ q : ℚ, c < (q:ℝ) → (q:ℝ) < T →
          t ∈ Ioo (0:ℝ) (q:ℝ) →
            ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
              volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧
                L*(c/(q:ℝ))^(1/(p.val-2)) < u (x,t)}) ∧
        (∀ᵐ t ∂volume.restrict (Ioo c T), P t) ∧
        (∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST), P (c*Real.exp (sigma/c))) ∧
        (∀ Q : ℝ → Prop,
          (∀ᵐ t ∂volume.restrict (Ioo c T), Q t) →
          ∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST), Q (c*Real.exp (sigma/c))) ∧
        (∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST),
          ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
            volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧ L0 < w (x,sigma)}) ∧
        (∀ q : ℚ, c < (q:ℝ) → (q:ℝ) < T →
          let kq : ℝ := (c/(q:ℝ))^a
          0 < kq ∧ kq < 1 ∧ c*kq^(2-p.val)=(q:ℝ) ∧
          ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            (volume.restrict {x | ∀ i, |x i| < 1}) {x | kq ≤ u (x,0)} ∧
          closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) (q:ℝ) ⊆ U ∧
          (∀ t : ℝ, c < t → t < T → ∃ q : ℚ, t < (q:ℝ) ∧
            (q:ℝ) < min (2*t) T) ∧
          (∀ t : ℝ, c < t → t < T → ∀ q : ℚ, t < (q:ℝ) →
            (q:ℝ) < 2*t → (c/(2*t))^a ≤ (c/(q:ℝ))^a) ∧
          (∀ sigma : ℝ,
            Real.exp (sigma/(c*(p.val-2))) =
              ((c*Real.exp (sigma/c))/c)^a)) := by
  obtain ⟨c,L,beta,hc,hc1,hL,hbeta,hbeta1,hRat⟩ :=
    dr63_rational_fraction_parent hn p hp alpha halpha halpha1
  refine ⟨c,L,beta,hc,hc1,hL,hbeta,hbeta1,?_⟩
  intro T U u hct hU hcover hu hnon hInt htrace hdonor
  let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
  let a : ℝ := 1/(p.val-2)
  let ST : ℝ := c*Real.log (T/c)
  let L0 : ℝ := L*(2:ℝ)^(-a)
  let w : PParabolic.Space n × ℝ → ℝ := fun z =>
    Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
  let κ : ℝ := 1/(c*(p.val-2))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hRatq := hRat T U u hct hU hcover hu hnon hInt htrace hdonor
  have hlevelFacts : ∀ q : ℚ, c < (q:ℝ) → (q:ℝ) < T →
      let kq : ℝ := (c/(q:ℝ))^a
      0 < kq ∧ kq < 1 ∧ c*kq^(2-p.val)=(q:ℝ) ∧
      ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
        (volume.restrict {x | ∀ i, |x i| < 1}) {x | kq ≤ u (x,0)} ∧
      closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) (q:ℝ) ⊆ U ∧
      (∀ t : ℝ, c < t → t < T → ∃ q : ℚ, t < (q:ℝ) ∧
        (q:ℝ) < min (2*t) T) ∧
      (∀ t : ℝ, c < t → t < T → ∀ q : ℚ, t < (q:ℝ) →
        (q:ℝ) < 2*t → (c/(2*t))^a ≤ (c/(q:ℝ))^a) ∧
      (∀ sigma : ℝ,
        Real.exp (sigma/(c*(p.val-2))) =
          ((c*Real.exp (sigma/c))/c)^a) := by
    intro q hcq hqT
    let kq : ℝ := (c/(q:ℝ))^a
    have hqpos : 0 < (q:ℝ) := lt_trans hc hcq
    have ha : 0 < a := by dsimp [a]; positivity
    have hratio : 0 < c/(q:ℝ) ∧ c/(q:ℝ) < 1 := by
      constructor
      · exact div_pos hc hqpos
      · rw [div_lt_iff₀ hqpos]
        nlinarith
    have hkqpos : 0 < kq := by dsimp [kq]; exact Real.rpow_pos_of_pos hratio.1 _
    have hkqlt : kq < 1 := by
      dsimp [kq]
      calc
        (c/(q:ℝ))^a < (1:ℝ)^a := Real.rpow_lt_rpow hratio.1.le hratio.2 ha
        _ = 1 := Real.one_rpow _
    have hexp : a*(2-p.val)=(-1:ℝ) := by
      dsimp [a]
      field_simp [(sub_pos.mpr hp).ne']
      ring
    have hkqtime : kq^(2-p.val)=(q:ℝ)/c := by
      dsimp [kq]
      calc
        ((c/(q:ℝ))^a)^(2-p.val)=(c/(q:ℝ))^(a*(2-p.val)) := by
          rw [← Real.rpow_mul hratio.1.le a (2-p.val)]
        _ = (c/(q:ℝ))^((-1:ℝ)) := by rw [hexp]
        _ = (q:ℝ)/c := by
          rw [show (-1:ℝ)=-(1:ℝ) by norm_num,Real.rpow_neg hratio.1.le,Real.rpow_one]
          field_simp [hc.ne',hqpos.ne']
    have hterminal : c*kq^(2-p.val)=(q:ℝ) := by
      rw [hkqtime]
      field_simp [hc.ne',hqpos.ne']
    have hset : {x : PParabolic.Space n | 1 ≤ u (x,0)} ⊆ {x | kq ≤ u (x,0)} := by
      intro x hx
      exact hkqlt.le.trans hx
    have hdonorq : ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
        (volume.restrict {x | ∀ i, |x i| < 1}) {x | kq ≤ u (x,0)} :=
      hdonor.trans (measure_mono hset)
    have hcoverq : closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) (q:ℝ) ⊆ U := by
      intro z hz
      exact hcover ⟨hz.1,⟨hz.2.1,hz.2.2.trans hqT.le⟩⟩
    have hselect : ∀ t : ℝ, c < t → t < T → ∃ q : ℚ, t < (q:ℝ) ∧
        (q:ℝ) < min (2*t) T := by
      intro t hct' htT
      have htop : t < min (2*t) T := by
        apply lt_min
        · nlinarith [hc,hct']
        · exact htT
      obtain ⟨q,hqt,hqmin⟩ := exists_rat_btwn htop
      exact ⟨q,hqt,hqmin⟩
    have hlevel : ∀ t : ℝ, c < t → t < T → ∀ q : ℚ, t < (q:ℝ) →
        (q:ℝ) < 2*t → (c/(2*t))^a ≤ (c/(q:ℝ))^a := by
      intro t hct' htT q htq hq2t
      have htimepos : 0 < 2*t := mul_pos (by norm_num) (lt_trans hc hct')
      have hqpos : 0 < (q:ℝ) := lt_trans (lt_trans hc hct') htq
      have hbase : c/(2*t) < c/(q:ℝ) := by
        rw [div_lt_div_iff₀ htimepos hqpos]
        nlinarith [hc,hq2t]
      exact Real.rpow_le_rpow
        (le_of_lt (div_pos hc htimepos)) hbase.le ha.le
    have hampTime (sigma : ℝ) :
        Real.exp (sigma/(c*(p.val-2))) =
          ((c*Real.exp (sigma/c))/c)^a := by
      have hamp : Real.exp (sigma/(c*(p.val-2))) =
          (Real.exp (sigma/c))^a := by
        rw [Real.rpow_def_of_pos (Real.exp_pos (sigma/c)),Real.log_exp]
        congr 1
        dsimp [a]
        field_simp [hc.ne',(sub_pos.mpr hp).ne']
      rw [hamp]
      congr 1
      field_simp [hc.ne']
    exact ⟨hkqpos,hkqlt,hterminal,hdonorq,hcoverq,hselect,hlevel,hampTime⟩
  refine ⟨?_,?_⟩
  · intro q hcq hqT
    have h := hRatq q hcq hqT
    simpa [K4,a] using h
  · let P : ℝ → Prop := fun t =>
      ENNReal.ofReal beta * volume K4 ≤
        volume {x | x ∈ K4 ∧ L*(c/(2*t))^(1/(p.val-2)) < u (x,t)}
    have hglobal : ∀ᵐ t ∂volume, ∀ q : ℚ, c < (q:ℝ) →
        (q:ℝ) < T → t ∈ Ioo (0:ℝ) (q:ℝ) →
        ENNReal.ofReal beta * volume K4 ≤
          volume {x | x ∈ K4 ∧ L*(c/(q:ℝ))^(1/(p.val-2)) < u (x,t)} := by
      apply ae_all_iff.mpr
      intro q
      by_cases hcq : c < (q:ℝ)
      · by_cases hqT : (q:ℝ) < T
        · have hqAE : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) (q:ℝ) →
              ENNReal.ofReal beta * volume K4 ≤
                volume {x | x ∈ K4 ∧ L*(c/(q:ℝ))^(1/(p.val-2)) < u (x,t)} :=
              (ae_restrict_iff' measurableSet_Ioo).mp (hRatq q hcq hqT)
          filter_upwards [hqAE] with t ht htc hqt htin
          exact ht htin
        · exact Eventually.of_forall fun _ _ hqT' _ => (hqT hqT').elim
      · exact Eventually.of_forall fun _ hcq' _ _ => (hcq hcq').elim
    have hsource : ∀ᵐ t ∂volume.restrict (Ioo c T), P t := by
      apply (ae_restrict_iff' measurableSet_Ioo).2
      filter_upwards [hglobal] with t ht htin
      rcases htin with ⟨htc,htT⟩
      have htop : t < min (2*t) T := by
        apply lt_min
        · nlinarith [hc,htc]
        · exact htT
      obtain ⟨q,hqt,hqmin⟩ := exists_rat_btwn htop
      have hcq : c < (q:ℝ) := htc.trans hqt
      have hqT : (q:ℝ) < T := lt_of_lt_of_le hqmin (min_le_right _ _)
      have hq2t : (q:ℝ) < 2*t := lt_of_lt_of_le hqmin (min_le_left _ _)
      have hqpos : 0 < (q:ℝ) := lt_trans hc hcq
      have hbase : c/(2*t) < c/(q:ℝ) := by
        rw [div_lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (lt_trans hc htc)) hqpos]
        nlinarith [hc,hq2t]
      have hpow : (c/(2*t))^a ≤ (c/(q:ℝ))^a :=
        Real.rpow_le_rpow
          (le_of_lt (div_pos hc (mul_pos (by norm_num : (0:ℝ)<2) (lt_trans hc htc))))
          hbase.le ha.le
      have hlevel : L*(c/(2*t))^a ≤ L*(c/(q:ℝ))^a :=
        mul_le_mul_of_nonneg_left hpow hL.le
      have hfrac := ht q hcq hqT ⟨lt_trans hc htc,hqt⟩
      have hsub : {x : PParabolic.Space n | x ∈ K4 ∧
          L*(c/(q:ℝ))^(1/(p.val-2)) < u (x,t)} ⊆
          {x | x ∈ K4 ∧ L*(c/(2*t))^(1/(p.val-2)) < u (x,t)} := by
        intro x hx
        refine ⟨hx.1,?_⟩
        apply lt_of_le_of_lt ?_ hx.2
        simpa [a] using hlevel
      have hfrac' : ENNReal.ofReal beta * volume K4 ≤
          volume {x | x ∈ K4 ∧ L*(c/(2*t))^(1/(p.val-2)) < u (x,t)} :=
        hfrac.trans (measure_mono hsub)
      simpa [P,K4] using hfrac'
    have hone : (1:ℝ)^(p.val-2)=1 := Real.one_rpow _
    let Θ : ℝ → ℝ := fun t =>
      Real.log (1+κ*(p.val-2)*1^(p.val-2)*t)/(κ*(p.val-2))
    have harg : 1+κ*(p.val-2)*1*(T-c)=T/c := by
      dsimp [κ]
      field_simp [hc.ne',(sub_pos.mpr hp).ne']
      ring
    have hTheta : Θ (T-c)=ST := by
      dsimp [Θ,ST]
      rw [hone,harg]
      dsimp [κ]
      field_simp [hc.ne',(sub_pos.mpr hp).ne']
    have hq (sigma : ℝ) :
        (Real.exp (κ*(p.val-2)*sigma)-1)/
            (κ*(p.val-2)*1^(p.val-2)) = c*(Real.exp (sigma/c)-1) := by
      rw [hone]
      have hexp : κ*(p.val-2)*sigma=sigma/c := by
        dsimp [κ]
        field_simp [hc.ne',(sub_pos.mpr hp).ne']
      rw [hexp]
      dsimp [κ]
      field_simp [hc.ne',(sub_pos.mpr hp).ne']
    have htransport := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_ae_time p.val 1 κ c T hp
      one_pos hκ hct P hsource
    dsimp only [] at htransport
    have hTheta' : Real.log (1+κ*(p.val-2)*1^(p.val-2)*(T-c))/
        (κ*(p.val-2))=ST := by simpa [Θ] using hTheta
    rw [hTheta'] at htransport
    have hlog : ∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST),
        P (c*Real.exp (sigma/c)) := by
      filter_upwards [htransport] with sigma hsigma
      have htime : c+
          (Real.exp (κ*(p.val-2)*sigma)-1)/
            (κ*(p.val-2)*1^(p.val-2)) = c*Real.exp (sigma/c) := by
        rw [hq sigma]
        ring
      rw [htime] at hsigma
      exact hsigma
    have hclock : ∀ Q : ℝ → Prop,
        (∀ᵐ t ∂volume.restrict (Ioo c T), Q t) →
        ∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST),
          Q (c*Real.exp (sigma/c)) := by
      intro Q hQ
      have htransportQ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exponential_transport_ae_time p.val 1 κ c T hp
        one_pos hκ hct Q hQ
      dsimp only [] at htransportQ
      rw [hTheta'] at htransportQ
      filter_upwards [htransportQ] with sigma hsigma
      have htime : c+
          (Real.exp (κ*(p.val-2)*sigma)-1)/
            (κ*(p.val-2)*1^(p.val-2)) = c*Real.exp (sigma/c) := by
        rw [hq sigma]
        ring
      rw [htime] at hsigma
      exact hsigma
    refine ⟨hglobal,hsource,hlog,hclock,?_⟩
    refine ⟨?_,hlevelFacts⟩
    filter_upwards [hlog] with sigma hsigma
    let E : ℝ := Real.exp (sigma/c)
    let low : ℝ := c/(2*(c*E))
    let amp : ℝ := Real.exp (sigma/(c*(p.val-2)))
    have hE : 0 < E := by dsimp [E]; exact Real.exp_pos _
    have hlow : 0 < low := by dsimp [low]; positivity
    have hamp : amp = E^a := by
      dsimp [amp,E]
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
      congr 1
      dsimp [a]
      field_simp [hc.ne',(sub_pos.mpr hp).ne']
    have hbaseid : E*(c/(2*(c*E)))=(1:ℝ)/2 := by
      dsimp [E]
      field_simp [hc.ne',(Real.exp_pos (sigma/c)).ne']
    have hfactor : amp*low^a=(2:ℝ)^(-a) := by
      rw [hamp]
      calc
        E^a*low^a=(E*low)^a := by
          rw [← Real.mul_rpow hE.le hlow.le]
        _ = ((1:ℝ)/2)^a := by rw [show E*low=1/2 by exact hbaseid]
        _ = (2:ℝ)^(-a) := by
          rw [div_eq_mul_inv,one_mul,Real.inv_rpow (by norm_num : (0:ℝ)≤2)]
          exact (Real.rpow_neg (by norm_num : (0:ℝ)≤2) a).symm
    have hlevel : amp*(L*low^a)=L0 := by
      dsimp [L0]
      rw [← hfactor]
      ring
    have hset : {x : PParabolic.Space n | x ∈ K4 ∧ L0 < w (x,sigma)} =
        {x | x ∈ K4 ∧ L*low^(1/(p.val-2)) < u (x,c*E)} := by
      ext x
      constructor
      · rintro ⟨hx,hxw⟩
        refine ⟨hx,?_⟩
        have hxw' : L0 < amp*u (x,c*E) := by
          simpa [w,E,amp] using hxw
        have hxmul : amp*(L*low^a) < amp*u (x,c*E) := by
          simpa [hlevel] using hxw'
        have hlt : L*low^a < u (x,c*E) :=
          (mul_lt_mul_iff_right₀ (by dsimp [amp]; positivity : 0 < amp)).mp hxmul
        simpa [a] using hlt
      · rintro ⟨hx,hxu⟩
        refine ⟨hx,?_⟩
        have hxu' : L*low^a < u (x,c*E) := by simpa [a] using hxu
        have hxmul : amp*(L*low^a) < amp*u (x,c*E) :=
          (mul_lt_mul_iff_right₀ (by dsimp [amp]; positivity : 0 < amp)).mpr hxu'
        have hxw' : L0 < amp*u (x,c*E) := by simpa [hlevel] using hxmul
        simpa [w,E,amp] using hxw'
    have hbound : ENNReal.ofReal beta * volume K4 ≤
        volume {x : PParabolic.Space n | x ∈ K4 ∧ L0 < w (x,sigma)} := by
      simpa [P,low,E,hset] using hsigma
    exact hbound


private theorem dr63_transform_actual_carrier {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (c T : ℝ) (hc : 0 < c) (hct : c < T)
    (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
    (hcover : closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) T ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (hnon : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) T), 0 ≤ u z)
    : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      let ST : ℝ := c*Real.log (T/c)
      let w : PParabolic.Space n × ℝ → ℝ := fun z =>
        Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
      let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        (Real.exp (z.2/(c*(p.val-2)))) • G (z.1,c*Real.exp (z.2/c))
      PParabolic.IsWeakSupersolutionWith p
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) ST) w GW ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) ST) w GW ∧
      PParabolic.IsWeakSupersolution p
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) ST) w ∧
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) ST), 0 ≤ w z) ∧
      (∀ sigma : ℝ, HasDerivAt (fun s : ℝ => c*Real.exp (s/c))
        (c*(Real.exp (sigma/c)*(1/c))) sigma) ∧
      (∀ sigma : ℝ, HasDerivAt (Real.exp ∘ (fun s : ℝ => s/(c*(p.val-2))))
        (Real.exp (sigma/(c*(p.val-2)))*(1/(c*(p.val-2)))) sigma) ∧
      (∀ sigma : ℝ, Real.exp (sigma/c) =
        (Real.exp (sigma/(c*(p.val-2))))^(p.val-2)) ∧
      (∀ sigma : ℝ,
        ((Real.exp (sigma/(c*(p.val-2)))*(1/(c*(p.val-2)))) /
          Real.exp (sigma/(c*(p.val-2)))) = 1/(c*(p.val-2))) ∧
      (∀ z, PParabolic.Equation.pFlux p (GW z) =
        (Real.exp (z.2/(c*(p.val-2))))^(p.val-1) •
          PParabolic.Equation.pFlux p (G (z.1,c*Real.exp (z.2/c)))) ∧
      (∀ sigma : ℝ, HasDerivAt (fun t : ℝ => c*Real.log (t/c))
        (c*((c*Real.exp (sigma/c)/c)⁻¹*(1/c))) (c*Real.exp (sigma/c))) ∧
      (∀ sigma : ℝ,
        c*(Real.exp (sigma/c)*(1/c)) =
          (Real.exp (sigma/(c*(p.val-2))))^(p.val-2)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < ST →
        ∃ M > 0, ∀ sigma ∈ Icc a b,
          c*(Real.exp (sigma/c)*(1/c)) ≤ M ∧
          c*((c*Real.exp (sigma/c)/c)⁻¹*(1/c)) ≤ M ∧
          Real.exp (sigma/(c*(p.val-2))) ≤ M ∧
          Real.exp (-sigma/(c*(p.val-2))) ≤ M) := by
  obtain ⟨G,hG,hraw⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_of_open_domain_supersolution hu
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let U0 : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) T
  have hK16open : IsOpen K16 := by
    classical
    have heq : K16 = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < 16} := by
      ext x
      simp [K16]
    rw [heq]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt (continuous_apply i).abs continuous_const)
  have hU0open : IsOpen U0 := by dsimp [U0]; exact hK16open.prod isOpen_Ioo
  have hU0sub : U0 ⊆ U := by
    intro z hz
    exact hcover ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
  have hraw0 : PParabolic.IsWeakSupersolutionWith p U0 u G :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_supersolution_restrict_open hU0open hU0sub hraw
  have htr := dr63_raw_transform p hp c T hc hct K16 hK16open
    hU0open (by intro z hz; exact hz) u G hraw0 hnon
  let ST : ℝ := c*Real.log (T/c)
  let w : PParabolic.Space n × ℝ → ℝ := fun z =>
    Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
  let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (Real.exp (z.2/(c*(p.val-2)))) • G (z.1,c*Real.exp (z.2/c))
  have hrawW : PParabolic.IsWeakSupersolutionWith p (K16 ×ˢ Ioo (0:ℝ) ST) w GW := by
    simpa [K16,ST,w,GW] using htr.1
  have hcohW : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (K16 ×ˢ Ioo (0:ℝ) ST) w GW :=
    hrawW.1.hasCoherentSpatialGradient
  have hweakW : PParabolic.IsWeakSupersolution p (K16 ×ˢ Ioo (0:ℝ) ST) w :=
    (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hrawW))
  have hnonW : ∀ᵐ z ∂volume.restrict (K16 ×ˢ Ioo (0:ℝ) ST), 0 ≤ w z := by
    simpa [K16,ST,w,GW] using htr.2
  have hAmpPower (sigma : ℝ) :
      (Real.exp (sigma/(c*(p.val-2))))^(p.val-2) = Real.exp (sigma/c) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    field_simp [hc.ne',(sub_pos.mpr hp).ne']
  have hTimeDeriv (sigma : ℝ) :
      HasDerivAt (fun s : ℝ => c*Real.exp (s/c))
        (c*(Real.exp (sigma/c)*(1/c))) sigma := by
    have hlin : HasDerivAt (fun s : ℝ => s/c) (1/c) sigma :=
      (hasDerivAt_id sigma).div_const c
    have h := (Real.hasDerivAt_exp (sigma/c)).comp sigma hlin
    simpa only [Function.comp_apply] using h.const_mul c
  have hAmpDeriv (sigma : ℝ) :
      HasDerivAt (Real.exp ∘ (fun s : ℝ => s/(c*(p.val-2))))
        (Real.exp (sigma/(c*(p.val-2)))*(1/(c*(p.val-2)))) sigma := by
    have hlin : HasDerivAt (fun s : ℝ => s/(c*(p.val-2)))
        (1/(c*(p.val-2))) sigma := (hasDerivAt_id sigma).div_const (c*(p.val-2))
    exact (Real.hasDerivAt_exp (sigma/(c*(p.val-2)))).comp sigma hlin
  have hInvDeriv (sigma : ℝ) :
      HasDerivAt (fun t : ℝ => c*Real.log (t/c))
        (c*((c*Real.exp (sigma/c)/c)⁻¹*(1/c))) (c*Real.exp (sigma/c)) := by
    have hlin : HasDerivAt (fun t : ℝ => t/c) (1/c)
        (c*Real.exp (sigma/c)) :=
      (hasDerivAt_id (c*Real.exp (sigma/c))).div_const c
    have hpos : 0 < (c*Real.exp (sigma/c))/c := by positivity
    have hlog := (Real.hasDerivAt_log hpos.ne').comp
      (c*Real.exp (sigma/c)) hlin
    simpa only [Function.comp_apply] using hlog.const_mul c
  have hTimeAmp (sigma : ℝ) :
      c*(Real.exp (sigma/c)*(1/c)) =
        (Real.exp (sigma/(c*(p.val-2))))^(p.val-2) := by
    rw [show c*(Real.exp (sigma/c)*(1/c)) = Real.exp (sigma/c) by field_simp]
    exact (hAmpPower sigma).symm
  have hBounds : ∀ a b : ℝ, 0 < a → a ≤ b → b < ST →
      ∃ M > 0, ∀ sigma ∈ Icc a b,
        c*(Real.exp (sigma/c)*(1/c)) ≤ M ∧
        c*((c*Real.exp (sigma/c)/c)⁻¹*(1/c)) ≤ M ∧
        Real.exp (sigma/(c*(p.val-2))) ≤ M ∧
        Real.exp (-sigma/(c*(p.val-2))) ≤ M := by
    intro a b ha hab hb
    have hSTpos : 0 < ST := by
      dsimp [ST]
      have hratio : 1 < T/c := (one_lt_div hc).2 hct
      exact mul_pos hc (Real.log_pos hratio)
    have hd : 0 < c*(p.val-2) := mul_pos hc (sub_pos.mpr hp)
    let M : ℝ := max (max (Real.exp (b/c)) (1/Real.exp (a/c)))
      (max (Real.exp (b/(c*(p.val-2)))) (Real.exp (-a/(c*(p.val-2)))))
    have hM : 0 < M := by dsimp [M]; positivity
    refine ⟨M,hM,?_⟩
    intro sigma hsigma
    rcases hsigma with ⟨has,hsb⟩
    have htimeLo : Real.exp (a/c) ≤ Real.exp (sigma/c) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right has hc.le)
    have htimeHi : Real.exp (sigma/c) ≤ Real.exp (b/c) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsb hc.le)
    have hinvVal : c*((c*Real.exp (sigma/c)/c)⁻¹*(1/c)) =
        1/Real.exp (sigma/c) := by
      field_simp [hc.ne', Real.exp_ne_zero]
    have hinv : 1/Real.exp (sigma/c) ≤ 1/Real.exp (a/c) := by
      apply (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).2
      simpa using htimeLo
    have hampHi : Real.exp (sigma/(c*(p.val-2))) ≤
        Real.exp (b/(c*(p.val-2))) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsb hd.le)
    have hampInv : Real.exp (-sigma/(c*(p.val-2))) ≤
        Real.exp (-a/(c*(p.val-2))) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hd.le
      linarith
    constructor
    · rw [show c*(Real.exp (sigma/c)*(1/c)) = Real.exp (sigma/c) by field_simp]
      exact (htimeHi.trans (le_trans (le_max_left _ _) (le_max_left _ _)))
    constructor
    · calc
        c*((c*Real.exp (sigma/c)/c)⁻¹*(1/c))
            = 1/Real.exp (sigma/c) := hinvVal
        _ ≤ 1/Real.exp (a/c) := hinv
        _ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    constructor
    · exact hampHi.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact hampInv.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨G,hG,hraw,hrawW,hcohW,hweakW,hnonW,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hTimeDeriv
  · exact hAmpDeriv
  · intro sigma
    exact (hAmpPower sigma).symm
  · intro sigma
    field_simp [Real.exp_ne_zero]
  · intro z
    simpa [GW] using PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p
      (Real.exp_pos _) (G (z.1,c*Real.exp (z.2/c)))
  · exact hInvDeriv
  · exact hTimeAmp
  · exact hBounds

private theorem dr63_transform_weak_test {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (c T : ℝ) (hc : 0 < c) (hct : c < T)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hcover : closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) T ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (hnon : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) T), 0 ≤ u z) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
      let U0 : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) T
      let ST : ℝ := c*Real.log (T/c)
      let W : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) ST
      let w : PParabolic.Space n × ℝ → ℝ := fun z =>
        Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
      let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        (Real.exp (z.2/(c*(p.val-2)))) • G (z.1,c*Real.exp (z.2/c))
      let κ : ℝ := 1/(c*(p.val-2))
      let Θ : ℝ → ℝ := fun t =>
        Real.log (1+κ*(p.val-2)*1^(p.val-2)*t)/(κ*(p.val-2))
      let q : ℝ → ℝ := fun s =>
        (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*1^(p.val-2))
      let V : PParabolic.Space n × ℝ → ℝ := fun z =>
        1⁻¹*Real.exp (κ*z.2)*u (z.1,c+q z.2)
      let GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        (1⁻¹*Real.exp (κ*z.2)) • G (z.1,c+q z.2)
      let UV : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) (Θ (T-c))
      PParabolic.IsWeakSupersolutionWith p W w GW ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p W w GW ∧
      PParabolic.IsWeakSupersolution p W w ∧
      (∀ᵐ z ∂volume.restrict W, 0 ≤ w z) ∧
      (∀ z, V z = w z) ∧ (∀ z, GV z = GW z) ∧
      (∀ t, c < t → Θ (t-c)=c*Real.log (t/c)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule UV, (∀ z, 0 ≤ φ.val z) →
        ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U0,
          (∃ ψU : PParabolic.Analysis.smoothTestSubmodule U,
            (∀ z, ψU.val z=ψ.val z) ∧ (∀ z, 0 ≤ ψU.val z)) ∧
          (∀ z, 0 ≤ ψ.val z) ∧
          (∀ z, ψ.val z = if c < z.2 then
            1⁻¹*Real.exp (κ*Θ (z.2-c))*φ.val (z.1,Θ (z.2-c)) else 0) ∧
          (∀ z, ψ.val z = if c < z.2 then
            Real.exp (κ*(c*Real.log (z.2/c)))*
              φ.val (z.1,c*Real.log (z.2/c)) else 0) ∧
          tsupport ψ.val ⊆ K16 ×ˢ Ioo c T ∧
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val) (volume.restrict U0) ∧
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val) (volume.restrict UV) ∧
          Integrable (fun z => V z*φ.val z) (volume.restrict UV) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z ∂volume.restrict UV) =
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U0) +
              κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
          0 ≤ κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
          κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ≤
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z ∂volume.restrict UV ∧
          0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U0) ∧
      (∀ sigma : ℝ, HasDerivAt (fun s : ℝ => c*Real.exp (s/c))
        (c*(Real.exp (sigma/c)*(1/c))) sigma) ∧
      (∀ sigma : ℝ, HasDerivAt (Real.exp ∘ (fun s : ℝ => s/(c*(p.val-2))))
        (Real.exp (sigma/(c*(p.val-2)))*(1/(c*(p.val-2)))) sigma) ∧
      (∀ sigma : ℝ, HasDerivAt (fun t : ℝ => c*Real.log (t/c))
        (c*((c*Real.exp (sigma/c)/c)⁻¹*(1/c))) (c*Real.exp (sigma/c))) ∧
      (∀ sigma : ℝ,
        c*(Real.exp (sigma/c)*(1/c)) =
          (Real.exp (sigma/(c*(p.val-2))))^(p.val-2)) ∧
      (∀ sigma : ℝ, Real.exp (sigma/c) =
        (Real.exp (sigma/(c*(p.val-2))))^(p.val-2)) ∧
      (∀ sigma : ℝ,
        ((Real.exp (sigma/(c*(p.val-2)))*(1/(c*(p.val-2)))) /
          Real.exp (sigma/(c*(p.val-2)))) = 1/(c*(p.val-2))) ∧
      (∀ z, PParabolic.Equation.pFlux p (GW z) =
        (Real.exp (z.2/(c*(p.val-2))))^(p.val-1) •
          PParabolic.Equation.pFlux p (G (z.1,c*Real.exp (z.2/c)))) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < ST →
        ∃ M > 0, ∀ sigma ∈ Icc a b,
          c*(Real.exp (sigma/c)*(1/c)) ≤ M ∧
          c*((c*Real.exp (sigma/c)/c)⁻¹*(1/c)) ≤ M ∧
          Real.exp (sigma/(c*(p.val-2))) ≤ M ∧
          Real.exp (-sigma/(c*(p.val-2))) ≤ M) := by
  obtain ⟨G,hG,hraw,hrawW,hcohW,hweakW,hnonW,hTime,hAmp,hPower,hRatio,hFlux,
    hInv,hTimeAmp,hBounds⟩ :=
    dr63_transform_actual_carrier p hp c T hc hct U hU hcover u hu hnon
  let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
  let U0 : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) T
  let ST : ℝ := c*Real.log (T/c)
  let W : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) ST
  let w : PParabolic.Space n × ℝ → ℝ := fun z =>
    Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
  let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (Real.exp (z.2/(c*(p.val-2)))) • G (z.1,c*Real.exp (z.2/c))
  let κ : ℝ := 1/(c*(p.val-2))
  let Θ : ℝ → ℝ := fun t =>
    Real.log (1+κ*(p.val-2)*1^(p.val-2)*t)/(κ*(p.val-2))
  let q : ℝ → ℝ := fun s =>
    (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*1^(p.val-2))
  let V : PParabolic.Space n × ℝ → ℝ := fun z => 1⁻¹*Real.exp (κ*z.2)*u (z.1,c+q z.2)
  let GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (1⁻¹*Real.exp (κ*z.2)) • G (z.1,c+q z.2)
  let UV : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) (Θ (T-c))
  have hK16open : IsOpen K16 := by
    classical
    have heq : K16 = ⋂ i : Fin n, {x : PParabolic.Space n | |x i| < 16} := by
      ext x
      simp [K16]
    rw [heq]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt (continuous_apply i).abs continuous_const)
  have hU0open : IsOpen U0 := by dsimp [U0]; exact hK16open.prod isOpen_Ioo
  have hU0sub : U0 ⊆ U := by
    intro z hz
    exact hcover ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
  have hraw0 : PParabolic.IsWeakSupersolutionWith p U0 u G :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.raw_weak_supersolution_restrict_open hU0open hU0sub hraw
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have htest := exists_dr63_weak_balance p 1 κ c T hp one_pos hκ hc hct
    hU0open K16 hK16open (by intro z hz; exact hz) u G hraw0 hnon
  dsimp only [] at htest
  have hone : (1:ℝ)^(p.val-2)=1 := Real.one_rpow _
  have harg' (t : ℝ) : 1+κ*(p.val-2)*1*(t-c)=t/c := by
    dsimp [κ]
    field_simp [hc.ne',(sub_pos.mpr hp).ne']
    ring
  have hTheta (t : ℝ) (ht : c<t) : Θ (t-c)=c*Real.log (t/c) := by
    dsimp [Θ]
    rw [hone,harg' t]
    dsimp [κ]
    field_simp [hc.ne',(sub_pos.mpr hp).ne']
  have hq (s : ℝ) : q s=c*(Real.exp (s/c)-1) := by
    dsimp [q]
    rw [hone]
    have hexp : κ*(p.val-2)*s=s/c := by
      dsimp [κ]
      field_simp [hc.ne',(sub_pos.mpr hp).ne']
    rw [hexp]
    dsimp [κ]
    field_simp [hc.ne',(sub_pos.mpr hp).ne']
  have htime (s : ℝ) : c+q s=c*Real.exp (s/c) := by rw [hq s]; ring
  have hamp (s : ℝ) : 1⁻¹*Real.exp (κ*s)=Real.exp (s/(c*(p.val-2))) := by
    dsimp [κ]
    rw [inv_one]
    field_simp [hc.ne',(sub_pos.mpr hp).ne']
  have htr := dr63_raw_transform p hp c T hc hct K16 hK16open
    hU0open (by intro z hz; exact hz) u G hraw0 hnon
  have hrawW : PParabolic.IsWeakSupersolutionWith p W w GW := by
    simpa [W,w,GW,ST,K16] using htr.1
  have hcohW : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p W w GW := hrawW.1.hasCoherentSpatialGradient
  have hweakW : PParabolic.IsWeakSupersolution p W w := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hrawW))
  have hnonW : ∀ᵐ z ∂volume.restrict W, 0 ≤ w z := by
    simpa [W,w,ST,K16] using htr.2
  refine ⟨G,hG,hraw,hrawW,hcohW,hweakW,hnonW,?_,?_,?_,?_,
    hTime,hAmp,hInv,hTimeAmp,hPower,hRatio,hFlux,hBounds⟩
  · intro z
    dsimp [V,w]
    rw [htime z.2,hamp z.2]
  · intro z
    dsimp [GV,GW]
    rw [htime z.2,hamp z.2]
  · exact hTheta
  · intro φ hφ
    obtain ⟨ψ,hformula,hsupport,hIu,hIv,hIR,hbalance,hsign⟩ := htest φ
    let ψU : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨ψ.val,ψ.property.1,ψ.property.2.1,ψ.property.2.2.trans hU0sub⟩
    have hformulaU : ∀ z, ψU.val z = if c<z.2 then
        1⁻¹*Real.exp (κ*Θ (z.2-c))*φ.val (z.1,Θ (z.2-c)) else 0 := by
      intro z
      exact hformula z
    have hformulaSource : ∀ z, ψU.val z = if c<z.2 then
        Real.exp (κ*(c*Real.log (z.2/c)))*φ.val (z.1,c*Real.log (z.2/c)) else 0 := by
      intro z
      by_cases hz : c<z.2
      · rw [hformulaU z, if_pos hz, if_pos hz, hTheta z.2 hz]
        simp [inv_one]
      · rw [hformulaU z, if_neg hz, if_neg hz]
    have hIuU : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψU.val) (volume.restrict U) :=
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen.integrable_weakIntegrand_compact_test hU hraw.1
        ψU.property.1 ψU.property.2.1 ψU.property.2.1 ψU.property.2.2
    have hFsupport : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val) ⊆ U0 := by
      intro z hz
      by_contra hnot
      have hnotT : z ∉ tsupport ψ.val := by
        intro hzT
        have hzC := hsupport hzT
        exact hnot ⟨hzC.1,⟨hc.trans hzC.2.1,hzC.2.2⟩⟩
      exact hz (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G ψ.val hnotT)
    have hEqInt :
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U) =
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U0) := by
      rw [← integral_indicator hU.measurableSet,← integral_indicator hU0open.measurableSet]
      rw [Set.indicator_eq_self.mpr (hFsupport.trans hU0sub),
        Set.indicator_eq_self.mpr hFsupport]
    obtain ⟨hψnon,hR,hRle⟩ := hsign hφ
    have hψUnon : ∀ z, 0 ≤ ψU.val z := by
      intro z
      change 0 ≤ ψ.val z
      exact hψnon z
    refine ⟨ψ,⟨ψU,⟨(by intro z; rfl),hψUnon⟩⟩,hψnon,
      hformulaU,hformulaSource,hsupport,hIu,hIv,hIR,?_,hR,hRle,?_⟩
    · exact hbalance
    · exact hraw0.2 ψ hψnon


private theorem dr63_step1_composition {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ c L beta : ℝ, 0 < c ∧ c < 1 ∧ 0 < L ∧ 0 < beta ∧ beta ≤ 1/2 ∧
      ∀ (T : ℝ) (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
        c < T → IsOpen U →
        closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) T ⊆ U →
        PParabolic.IsWeakSupersolution p U u →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) T), 0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,0))
          (volume.restrict {x | ∀ i, |x i| < 1}) →
        (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
          (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
            |u (x,t)-u (x,0)|) < epsilon*h) →
        ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
          (volume.restrict {x | ∀ i, |x i| < 1}) {x | 1 ≤ u (x,0)} →
        let a : ℝ := 1/(p.val-2)
        let ST : ℝ := c*Real.log (T/c)
        let L0 : ℝ := L*(2:ℝ)^(-a)
        let w : PParabolic.Space n × ℝ → ℝ := fun z =>
          Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
        (∀ q : ℚ, c < (q:ℝ) → (q:ℝ) < T →
          ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) (q:ℝ)),
            ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
              volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧
                L*(c/(q:ℝ))^(1/(p.val-2)) < u (x,t)}) ∧
        let P : ℝ → Prop := fun t =>
          ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
            volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧
              L*(c/(2*t))^(1/(p.val-2)) < u (x,t)}
        (∀ᵐ t ∂volume, ∀ q : ℚ, c < (q:ℝ) → (q:ℝ) < T →
          t ∈ Ioo (0:ℝ) (q:ℝ) →
            ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
              volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧
                L*(c/(q:ℝ))^(1/(p.val-2)) < u (x,t)}) ∧
        (∀ᵐ t ∂volume.restrict (Ioo c T), P t) ∧
        (∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST), P (c*Real.exp (sigma/c))) ∧
        (∀ Q : ℝ → Prop,
          (∀ᵐ t ∂volume.restrict (Ioo c T), Q t) →
          ∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST), Q (c*Real.exp (sigma/c))) ∧
        (∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST),
          ENNReal.ofReal beta * volume {x : PParabolic.Space n | ∀ i, |x i| < 4} ≤
            volume {x | x ∈ {x : PParabolic.Space n | ∀ i, |x i| < 4} ∧ L0 < w (x,sigma)}) ∧
        (∀ q : ℚ, c < (q:ℝ) → (q:ℝ) < T →
          let kq : ℝ := (c/(q:ℝ))^a
          0 < kq ∧ kq < 1 ∧ c*kq^(2-p.val)=(q:ℝ) ∧
          ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
            (volume.restrict {x | ∀ i, |x i| < 1}) {x | kq ≤ u (x,0)} ∧
          closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) (q:ℝ) ⊆ U ∧
          (∀ t : ℝ, c < t → t < T → ∃ q : ℚ, t < (q:ℝ) ∧
            (q:ℝ) < min (2*t) T) ∧
          (∀ t : ℝ, c < t → t < T → ∀ q : ℚ, t < (q:ℝ) →
            (q:ℝ) < 2*t → (c/(2*t))^a ≤ (c/(q:ℝ))^a) ∧
          (∀ sigma : ℝ,
            Real.exp (sigma/(c*(p.val-2))) =
              ((c*Real.exp (sigma/c))/c)^a))  := by
  exact dr63_rational_to_logarithmic_fraction hn p hp alpha halpha halpha1

private theorem dr63_step2_composition {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (c T : ℝ) (hc : 0 < c) (hct : c < T)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hcover : closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) T ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (hnon : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) T), 0 ≤ u z) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
      let U0 : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) T
      let ST : ℝ := c*Real.log (T/c)
      let W : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) ST
      let w : PParabolic.Space n × ℝ → ℝ := fun z =>
        Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
      let GW : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        (Real.exp (z.2/(c*(p.val-2)))) • G (z.1,c*Real.exp (z.2/c))
      let κ : ℝ := 1/(c*(p.val-2))
      let Θ : ℝ → ℝ := fun t =>
        Real.log (1+κ*(p.val-2)*1^(p.val-2)*t)/(κ*(p.val-2))
      let q : ℝ → ℝ := fun s =>
        (Real.exp (κ*(p.val-2)*s)-1)/(κ*(p.val-2)*1^(p.val-2))
      let V : PParabolic.Space n × ℝ → ℝ := fun z =>
        1⁻¹*Real.exp (κ*z.2)*u (z.1,c+q z.2)
      let GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        (1⁻¹*Real.exp (κ*z.2)) • G (z.1,c+q z.2)
      let UV : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) (Θ (T-c))
      PParabolic.IsWeakSupersolutionWith p W w GW ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p W w GW ∧
      PParabolic.IsWeakSupersolution p W w ∧
      (∀ᵐ z ∂volume.restrict W, 0 ≤ w z) ∧
      (∀ z, V z = w z) ∧ (∀ z, GV z = GW z) ∧
      (∀ t, c < t → Θ (t-c)=c*Real.log (t/c)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule UV, (∀ z, 0 ≤ φ.val z) →
        ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U0,
          (∃ ψU : PParabolic.Analysis.smoothTestSubmodule U,
            (∀ z, ψU.val z=ψ.val z) ∧ (∀ z, 0 ≤ ψU.val z)) ∧
          (∀ z, 0 ≤ ψ.val z) ∧
          (∀ z, ψ.val z = if c < z.2 then
            1⁻¹*Real.exp (κ*Θ (z.2-c))*φ.val (z.1,Θ (z.2-c)) else 0) ∧
          (∀ z, ψ.val z = if c < z.2 then
            Real.exp (κ*(c*Real.log (z.2/c)))*
              φ.val (z.1,c*Real.log (z.2/c)) else 0) ∧
          tsupport ψ.val ⊆ K16 ×ˢ Ioo c T ∧
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val) (volume.restrict U0) ∧
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val) (volume.restrict UV) ∧
          Integrable (fun z => V z*φ.val z) (volume.restrict UV) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z ∂volume.restrict UV) =
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U0) +
              κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
          0 ≤ κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ∧
          κ*(∫ z, V z*φ.val z ∂volume.restrict UV) ≤
            ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V GV φ.val z ∂volume.restrict UV ∧
          0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂volume.restrict U0) ∧
      (∀ sigma : ℝ, HasDerivAt (fun s : ℝ => c*Real.exp (s/c))
        (c*(Real.exp (sigma/c)*(1/c))) sigma) ∧
      (∀ sigma : ℝ, HasDerivAt (Real.exp ∘ (fun s : ℝ => s/(c*(p.val-2))))
        (Real.exp (sigma/(c*(p.val-2)))*(1/(c*(p.val-2)))) sigma) ∧
      (∀ sigma : ℝ, HasDerivAt (fun t : ℝ => c*Real.log (t/c))
        (c*((c*Real.exp (sigma/c)/c)⁻¹*(1/c))) (c*Real.exp (sigma/c))) ∧
      (∀ sigma : ℝ,
        c*(Real.exp (sigma/c)*(1/c)) =
          (Real.exp (sigma/(c*(p.val-2))))^(p.val-2)) ∧
      (∀ sigma : ℝ, Real.exp (sigma/c) =
        (Real.exp (sigma/(c*(p.val-2))))^(p.val-2)) ∧
      (∀ sigma : ℝ,
        ((Real.exp (sigma/(c*(p.val-2)))*(1/(c*(p.val-2)))) /
          Real.exp (sigma/(c*(p.val-2)))) = 1/(c*(p.val-2))) ∧
      (∀ z, PParabolic.Equation.pFlux p (GW z) =
        (Real.exp (z.2/(c*(p.val-2))))^(p.val-1) •
          PParabolic.Equation.pFlux p (G (z.1,c*Real.exp (z.2/c)))) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → b < ST →
        ∃ M > 0, ∀ sigma ∈ Icc a b,
          c*(Real.exp (sigma/c)*(1/c)) ≤ M ∧
          c*((c*Real.exp (sigma/c)/c)⁻¹*(1/c)) ≤ M ∧
          Real.exp (sigma/(c*(p.val-2))) ≤ M ∧
          Real.exp (-sigma/(c*(p.val-2))) ≤ M)  := by
  exact dr63_transform_weak_test p hp c T hc hct U hU hcover u hu hnon


theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr63_source_parent {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (alpha : ℝ)
    (halpha : 0 < alpha) (halpha1 : alpha < 1) :
    ∃ c L0 beta : ℝ, 0 < c ∧ c < 1 ∧ 0 < L0 ∧ 0 < beta ∧ beta ≤ 1/2 ∧
      ∀ (T : ℝ) (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
        c < T → IsOpen U →
        closure {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Icc (0:ℝ) T ⊆ U →
        PParabolic.IsWeakSupersolution p U u →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo (0:ℝ) T), 0 ≤ u z) →
        Integrable (fun x : PParabolic.Space n => u (x,0))
          (volume.restrict {x | ∀ i, |x i| < 1}) →
        (∀ epsilon > 0, ∃ delta > 0, ∀ h : ℝ, 0 < h → h < delta →
          (∫ t in Ioo (0:ℝ) h, ∫ x in {x : PParabolic.Space n | ∀ i, |x i| < 1},
            |u (x,t)-u (x,0)|) < epsilon*h) →
        ENNReal.ofReal alpha * volume {x : PParabolic.Space n | ∀ i, |x i| < 1} ≤
          (volume.restrict {x | ∀ i, |x i| < 1}) {x | 1 ≤ u (x,0)} →
        let ST : ℝ := c*Real.log (T/c)
        let K16 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
        let K4 : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 4}
        let W : Set (PParabolic.Space n × ℝ) := K16 ×ˢ Ioo (0:ℝ) ST
        let w : PParabolic.Space n × ℝ → ℝ := fun z =>
          Real.exp (z.2/(c*(p.val-2)))*u (z.1,c*Real.exp (z.2/c))
        PParabolic.IsWeakSupersolution p W w ∧
        (∀ᵐ z ∂volume.restrict W, 0 ≤ w z) ∧
        ∀ᵐ sigma ∂volume.restrict (Ioo (0:ℝ) ST),
          ENNReal.ofReal beta * volume K4 ≤
            volume {x | x ∈ K4 ∧ L0 < w (x,sigma)} := by
  obtain ⟨c,L,beta,hc,hc1,hL,hbeta,hbeta1,hStep1⟩ :=
    Wiener.Resolutivity.Regularity.dr63_step1_composition hn p hp alpha halpha halpha1
  let a : ℝ := 1/(p.val-2)
  let L0 : ℝ := L*(2:ℝ)^(-a)
  have ha : 0 < a := by dsimp [a]; positivity
  have hL0 : 0 < L0 := by
    dsimp [L0]
    exact mul_pos hL (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)
  refine ⟨c,L0,beta,hc,hc1,hL0,hbeta,hbeta1,?_⟩
  intro T U u hct hU hcover hu hnon hInt htrace hdonor
  have hStep1out := hStep1 T U u hct hU hcover hu hnon hInt htrace hdonor
  obtain ⟨_hRationalTime,_hGlobalTime,_hSourceTime,_hLogTime,_hClockPreservation,
    hfraction,_hlevelFacts⟩ := hStep1out
  have hStep2out := Wiener.Resolutivity.Regularity.dr63_step2_composition p hp c T hc hct U hU hcover u hu hnon
  obtain ⟨G,_hG,_hraw,hrawW,_hcohW,hweakW,hnonW,_hV,_hGV,_hClock,_hTests,
    _hTime,_hAmp,_hInv,_hTimeAmp,_hPower,_hRatio,_hFlux,_hBounds⟩ := hStep2out
  exact ⟨hweakW,hnonW,hfraction⟩

end Wiener.Resolutivity.Regularity
