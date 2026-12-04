/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The zero-source evolution and its initial interval bound give a continuous
representative on the full domain and identify it with the original path at
every interior time. -/
module

public import PParabolic.Existence.Reaction.IntervalPreservation
public import PParabolic.Regularity.Degenerate.ReplacementFlux.RawReplacement
public import PParabolic.Equation.Weak.Basic.Adapters
public import PParabolic.Regularity.Singular.Lower.Exponent
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularRepresentative
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.IsEvolutionSolution
end Wiener.LocalEnergy.Singular.IsEvolutionSolution
namespace Wiener.LocalEnergy.Singular.IsWeakSolutionOn
end Wiener.LocalEnergy.Singular.IsWeakSolutionOn


public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener Wiener.Evolution Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Singular

private theorem cylinderMeasure_eq_volume_restrict {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (D ×ˢ Ioo b T) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  rfl

private theorem subcylinder_bounds {n : ℕ} {D E : Set (PParabolic.Space n)} {b T a c : ℝ}
    (hac : a < c) (hE : E.Nonempty)
    (hsub : closure (PParabolic.spaceTimeCylinder E a c) ⊆ PParabolic.spaceTimeCylinder D b T) :
    E ⊆ D ∧ b < a ∧ c < T := by
  obtain ⟨x₀, hx₀⟩ := hE
  have hclosure : closure (PParabolic.spaceTimeCylinder E a c) = closure E ×ˢ Icc a c := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hac.ne]
  have hleft : (x₀,a) ∈ closure (PParabolic.spaceTimeCylinder E a c) := by
    rw [hclosure]
    exact ⟨subset_closure hx₀, left_mem_Icc.mpr hac.le⟩
  have hright : (x₀,c) ∈ closure (PParabolic.spaceTimeCylinder E a c) := by
    rw [hclosure]
    exact ⟨subset_closure hx₀, right_mem_Icc.mpr hac.le⟩
  have hL := hsub hleft
  have hR := hsub hright
  refine ⟨?_, hL.2.1, hR.2.2⟩
  intro x hx
  have hmid : a < (a+c)/2 ∧ (a+c)/2 < c := by constructor <;> linarith
  have hmem : (x,(a+c)/2) ∈ PParabolic.spaceTimeCylinder E a c := ⟨hx,hmid⟩
  exact (hsub (subset_closure hmem)).1

private theorem empty_hasEnergyOn {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {b T a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (_h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (∅ : Set (PParabolic.Space n)) a c V G := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (PParabolic.Space n)) a c = 0 := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.restrict_empty, Measure.zero_prod]
  refine ⟨?_, ?_, ?_⟩
  · rw [hμ]
    exact memLp_measure_zero
  · rw [hμ]
    exact memLp_measure_zero
  · filter_upwards with t
    intro i φ _ _ _
    simp only [Measure.restrict_empty, integral_zero_measure, neg_zero]

private theorem full_energy_on_compact_subcylinder {n : ℕ} {p : PParabolic.Exponent}
    {D E : Set (PParabolic.Space n)} {b T a c : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) (hac : a < c)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder E a c)))
    (hsub : closure (PParabolic.spaceTimeCylinder E a c) ⊆ PParabolic.spaceTimeCylinder D b T) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a c V G := by
  by_cases hE : E.Nonempty
  · obtain ⟨hED,hba,hcT⟩ := subcylinder_bounds hac hE hsub
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := h) hED (fun _ ht => ⟨hba.trans ht.1, ht.2.trans hcT⟩))
  · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
    subst E
    exact empty_hasEnergyOn h

private theorem fullEnergy_to_openWeak {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0) :
    PParabolic.IsWeakSolution p (D ×ˢ Ioo b T) V := by
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict U := by
    dsimp [U]
    exact cylinderMeasure_eq_volume_restrict D b T
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U V := by
    refine ⟨?_, ?_⟩
    · rw [← hmeasure]
      exact hEnergy.value_memLp.aestronglyMeasurable
    · intro E hE a c hac hcompact hsub
      by_cases hEnonempty : E.Nonempty
      · obtain ⟨hED,hba,hcT⟩ := subcylinder_bounds hac hEnonempty hsub
        have hbounded : Bornology.IsBounded E :=
          (hcompact.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hac)
        obtain ⟨z,hz,hzV⟩ :=
          (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hEnergy) hED (fun _ ht => ⟨hba.trans ht.1,ht.2.trans hcT⟩))))
            hE hbounded)
        exact ⟨z,hz,by filter_upwards [hzV] with t ht; exact ht.1⟩
      · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEnonempty
        subst E
        refine ⟨0, MemLp.zero, ?_⟩
        have hsp : PParabolic.FunctionSpaces.spatialMeasure (∅ : Set (PParabolic.Space n)) = 0 := by simp [PParabolic.FunctionSpaces.spatialMeasure]
        filter_upwards with t
        simp only [hsp, Filter.EventuallyEq, ae_zero, Filter.eventually_bot]
  refine ⟨hlocal, G, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [← hmeasure]
      exact hEnergy.gradient_memLp.aestronglyMeasurable
    · intro E hE a c hac hcompact hsub
      exact full_energy_on_compact_subcylinder hEnergy hac hcompact hsub
  · intro φ
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G φ y ∂volume.restrict U) = 0
    rw [← hmeasure]
    exact heq φ


/-- The original zero-source evolution data produce a raw solution on the full
open cylinder, its literal interval bound, and the H-path identity on almost
every time slice. No weak representative is assumed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.IsEvolutionSolution.exists_weak_representative_from_initial_interval
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (u₀ : PParabolic.FunctionSpaces.ValueLp D) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hbD hp hbt u₀ (fun _ _ _ => 0) u)
    (M : ℝ)
    (hinitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u₀ x ∧ u₀ x ≤ M) :
    ∃ f : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSolution p (D ×ˢ Ioo b T) f ∧
      (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ∀ ht : t ∈ Ioo b T,
          (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior u ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ)) := by
  rcases hsol with ⟨_hinitialValue,z,d,hw⟩
  let zS : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hD := fun t =>
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hFull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hbD hp u zS d :=
    hw.toFullEnergyWitness hp
  have hforced : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hbD hp (fun _ => 0) zS d := by
    filter_upwards [hw.2.2.2.2] with t ht
    intro v
    simpa only [zS, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht v
  obtain ⟨V,G,hEnergy,hLocal,hShare⟩ :=
    PParabolic.Regularity.Internal.Necessity.exists_raw_homogeneous_with_full_energy hn p hD hbD hp hbt u zS d hFull hforced
  have hweak : PParabolic.IsWeakSolution p (D ×ˢ Ioo b T) V :=
    Wiener.LocalEnergy.Singular.fullEnergy_to_openWeak hEnergy hLocal.equation
  have hreaction : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T 0 (fun _ _ _ => (0 : ℝ)) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
    exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
  have hsource : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hbD hp hbt u₀ (fun _ _ _ => 0) u :=
    ⟨_hinitialValue,z,d,hw⟩
  have hclosed := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.interval_invariant hp hbt hreaction hsource hinitial
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  have horder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior u t x ∧ PParabolic.FunctionSpaces.Evolution.HPath.interior u t x ≤ M := by
    filter_upwards with t
    filter_upwards [hclosed (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hx
  have hshareTime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.FunctionSpaces.Evolution.HPath.interior u t :=
    hShare.mono fun _ hs => hs.1
  have hVmem : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => V (y.1,y.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hEnergy.value_memLp
  have hboundSubtype : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ M :=
    PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices hbD u M hVmem.aestronglyMeasurable hshareTime horder
  have hboundRaw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y ∧ V y ≤ M :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hboundSubtype
  have hboundAbs : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b T), |V y| ≤ M := by
    rw [← Wiener.LocalEnergy.Singular.cylinderMeasure_eq_volume_restrict D b T]
    filter_upwards [hboundRaw] with y hy
    exact abs_le.mpr ⟨by linarith, hy.2⟩
  have hshareReal : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ ht : t ∈ Ioo b T,
        (fun x : PParabolic.Space n => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior u ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hshareTime] with t ht
    intro ht'
    exact ht
  exact ⟨V,hweak,hboundAbs,hshareReal⟩
private theorem ae_eq_on_open_product_slices {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ)
    (V f : PParabolic.Space n × ℝ → ℝ)
    (hVf : V =ᵐ[volume.restrict (D ×ˢ Ioo b T)] f) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x : PParabolic.Space n => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => f (x,t) := by
  let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  have hmeasure : μ.prod ν = volume.restrict (D ×ˢ Ioo b T) := by
    dsimp [μ, ν, PParabolic.FunctionSpaces.spatialMeasure]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hprod : ∀ᵐ z ∂(μ.prod ν), V z = f z := by
    rw [hmeasure]
    exact hVf
  have hswap : ∀ᵐ z ∂(ν.prod μ), V (z.2,z.1) = f (z.2,z.1) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.tendsto_ae hprod
  have hiter := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [hiter] with t ht
  exact ht

private theorem exists_mem_of_ae_on_open_real {S : Set ℝ}
    (hS : IsOpen S) (hne : S.Nonempty) (P : ℝ → Prop)
    (hP : ∀ᵐ x ∂volume.restrict S, P x) :
    ∃ x, x ∈ S ∧ P x := by
  have hvol : volume S ≠ 0 := hS.measure_ne_zero volume hne
  have hnull : volume.restrict S {x | ¬ P x} = 0 := ae_iff.mp hP
  by_contra hnone
  have hsub : S ⊆ {x | ¬ P x} := by
    intro x hxS hPx
    exact hnone ⟨x, hxS, hPx⟩
  have hzero : volume S = 0 := by
    apply le_antisymm
    · calc
        volume S = volume.restrict S S := by simp [Measure.restrict_apply, hS.measurableSet]
        _ ≤ volume.restrict S {x | ¬ P x} := measure_mono hsub
        _ = 0 := hnull
    · positivity
  exact hvol hzero

/-- A continuous regular representative agrees with the original continuous
L² path at every interior time. The only PDE input is the source open-domain
weak equation; the section premise is the original representative relation. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.IsWeakSolutionOn.exists_continuous_representative_eq_HPath_every_interior_slice
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ) (_hbt : b < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : PParabolic.IsWeakSolution p (D ×ˢ Ioo b T) f)
    (M : ℝ) (_hM : 0 ≤ M)
    (hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hslice : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ ht : t ∈ Ioo b T,
        (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior u ⟨t, ht.1, ht.2⟩ : PParabolic.Space n → ℝ)) :
    ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (D ×ˢ Ioo b T) ∧
      V =ᵐ[volume.restrict (D ×ˢ Ioo b T)] f ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        (fun x : PParabolic.Space n => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ) := by
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  have hU : IsOpen U := by dsimp [U]; exact hD.prod isOpen_Ioo
  obtain ⟨G,hraw⟩ := PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU f hf
  obtain ⟨V,hVcont,hVf,_,_,_⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_singular_continuous_homogeneous_representative
      hn p hpLow hpHigh U hU f G hraw M hbound
  have hVfslice := Wiener.LocalEnergy.Singular.ae_eq_on_open_product_slices D b T V f hVf
  have hgood : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ ht : t ∈ Ioo b T,
        (fun x : PParabolic.Space n => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior u ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ) := by
    filter_upwards [hVfslice, hslice] with t hVft hft ht
    exact hVft.trans (hft ht)
  refine ⟨V,hVcont,hVf,?_⟩
  intro t₀
  let ρ : ℝ := min ((t₀.val-b)/2) ((T-t₀.val)/2)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by linarith [t₀.property.1]) (by linarith [t₀.property.2])
  let r : ℕ → ℝ := fun k => min ((1/2:ℝ)^k) ρ
  have hr (k : ℕ) : 0 < r k := by
    dsimp [r]
    exact lt_min (pow_pos (by norm_num : (0:ℝ)<(1/2:ℝ)) k) hρ
  let S : ℕ → Set ℝ := fun k => Ioo b T ∩ Metric.ball t₀.val (r k)
  have hSopen (k : ℕ) : IsOpen (S k) := isOpen_Ioo.inter Metric.isOpen_ball
  have hSnonempty (k : ℕ) : (S k).Nonempty := by
    refine ⟨t₀.val, t₀.property, Metric.mem_ball_self (hr k)⟩
  have hSsubset (k : ℕ) : S k ⊆ Ioo b T := inter_subset_left
  choose s hs using fun k => Wiener.LocalEnergy.Singular.exists_mem_of_ae_on_open_real (hSopen k) (hSnonempty k)
    (fun x => x ∈ Ioo b T ∧ x ∈ Metric.ball t₀.val (r k) ∧
      ∀ ht : x ∈ Ioo b T,
        (fun y : PParabolic.Space n => V (y,x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior u ⟨x,ht.1,ht.2⟩ : PParabolic.Space n → ℝ))
    (by
      have hgoodS : ∀ᵐ x ∂volume.restrict (S k),
          ∀ ht : x ∈ Ioo b T,
            (fun y : PParabolic.Space n => V (y,x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior u ⟨x,ht.1,ht.2⟩ : PParabolic.Space n → ℝ) :=
        ae_mono (Measure.restrict_mono (hSsubset k) le_rfl) hgood
      filter_upwards [hgoodS, ae_restrict_mem (hSopen k).measurableSet] with x hxGood hxS
      exact ⟨hxS.1, hxS.2, hxGood⟩)
  let τ : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T := fun k => ⟨s k, (hs k).2.1.1, (hs k).2.1.2⟩
  have hτgood (k : ℕ) :
      (fun x : PParabolic.Space n => V (x,(τ k).val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior u (τ k) : PParabolic.Space n → ℝ) := by
    exact (hs k).2.2.2 ((τ k).property)
  have hτdist (k : ℕ) : dist (τ k).val t₀.val < (1/2:ℝ)^k := by
    have hb := Metric.mem_ball.mp (hs k).2.2.1
    exact lt_of_lt_of_le hb (min_le_left _ _)
  have hpow : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hτ : Tendsto τ atTop (𝓝 t₀) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hev := hpow.eventually (Iio_mem_nhds hε)
    filter_upwards [hev] with k hk
    change dist (τ k).val t₀.val < ε
    exact lt_trans (hτdist k) hk
  have huτ : Tendsto (fun k : ℕ => PParabolic.FunctionSpaces.Evolution.HPath.interior u (τ k)) atTop
      (𝓝 (PParabolic.FunctionSpaces.Evolution.HPath.interior u t₀)) :=
    (u.continuous_interior.continuousAt.tendsto).comp hτ
  have hmeasure := MeasureTheory.tendstoInMeasure_of_tendsto_Lp huτ
  obtain ⟨ns,hns,hpoint⟩ := hmeasure.exists_seq_tendsto_ae
  have htimeSeq : Tendsto (fun i : ℕ => τ (ns i)) atTop (𝓝 t₀) :=
    hτ.comp hns.tendsto_atTop
  have hpointAll : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : ℕ,
        V (x,(τ (ns i)).val) = PParabolic.FunctionSpaces.Evolution.HPath.interior u (τ (ns i)) x := by
    apply ae_all_iff.mpr
    intro i
    exact hτgood (ns i)
  have htimeReal : Tendsto (fun i : ℕ => (τ (ns i)).val) atTop (𝓝 t₀.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp htimeSeq
  have hmap (x : PParabolic.Space n) : Tendsto (fun i : ℕ => (x,(τ (ns i)).val)) atTop
      (𝓝 (x,t₀.val)) := by
    simpa only [nhds_prod_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).prodMk htimeReal
  have hVpath (x : PParabolic.Space n) (hx : x ∈ D) :
      Tendsto (fun i : ℕ => V (x,(τ (ns i)).val)) atTop
        (𝓝 (V (x,t₀.val))) := by
    have hz : (x,t₀.val) ∈ U := ⟨hx,t₀.property⟩
    have hVAt : ContinuousAt V (x,t₀.val) :=
      (hVcont (x,t₀.val) hz).continuousAt (hU.mem_nhds hz)
    exact hVAt.tendsto.comp (hmap x)
  have hresult : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      V (x,t₀.val) = PParabolic.FunctionSpaces.Evolution.HPath.interior u t₀ x := by
    filter_upwards [hpoint,hpointAll,ae_restrict_mem hD.measurableSet] with x hxConv hxEq hxD
    have hVlim := hVpath x hxD
    have hpathToV : Tendsto
        (fun i : ℕ => PParabolic.FunctionSpaces.Evolution.HPath.interior u (τ (ns i)) x) atTop (𝓝 (V (x,t₀.val))) :=
      hVlim.congr' (Eventually.of_forall fun i => hxEq i)
    exact (tendsto_nhds_unique hxConv hpathToV).symm
  change (fun x : PParabolic.Space n => V (x,t₀.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (PParabolic.FunctionSpaces.Evolution.HPath.interior u t₀ : PParabolic.Space n → ℝ)
  exact hresult



/-- The original source solution and its initial interval data generate the
full-domain continuous regular representative and its every-time H-path identity. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.IsEvolutionSolution.exists_continuous_representative_eq_HPath_every_interior_slice
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T) (u₀ : PParabolic.FunctionSpaces.ValueLp D) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hsource : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hD hbD
      (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) hbt u₀
      (fun _ _ _ => 0) u)
    (M : ℝ) (hM : 0 ≤ M)
    (hinitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u₀ x ∧ u₀ x ≤ M) :
    ∃ f V : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSolution p (D ×ˢ Ioo b T) f ∧
      ContinuousOn V (D ×ˢ Ioo b T) ∧
      V =ᵐ[volume.restrict (D ×ˢ Ioo b T)] f ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        (fun x : PParabolic.Space n => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) := by
  have hpEnergy := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  obtain ⟨f,hf,hbound,hslice⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.IsEvolutionSolution.exists_weak_representative_from_initial_interval
      hn p hD hbD hpEnergy hbt u₀ u hsource M hinitial
  obtain ⟨V,hVcont,hVf,hVslices⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.IsWeakSolutionOn.exists_continuous_representative_eq_HPath_every_interior_slice
      hn p hpLow hpHigh D hD b T hbt u f hf M hM hbound hslice
  exact ⟨f,V,hf,hVcont,hVf,hVslices⟩



end Wiener.LocalEnergy.Singular

