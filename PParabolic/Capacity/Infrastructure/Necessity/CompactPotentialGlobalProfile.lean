/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.ZeroExtensionRestriction
public import PParabolic.Equation.Weak.LocalSobolevCoherence
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Filter Wiener
open Wiener.LocalEnergy.Weak Wiener.Comparison
open scoped ENNReal Topology

namespace Wiener.Necessity

private theorem globalZeroExtension_add_value {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (u v : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u + PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v).val.fst =ᵐ[volume]
      D.indicator ((u + v).val.fst : PParabolic.Space n → ℝ) := by
  have hu := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD u
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u)).1 rfl
  have hv := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD v
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v)).1 rfl
  have hsum : (u + v).val.fst =ᵐ[volume.restrict D]
      (u.val.fst : PParabolic.Space n → ℝ) + v.val.fst := by
    change (u.val.fst + v.val.fst) =ᵐ[volume.restrict D]
      (u.val.fst : PParabolic.Space n → ℝ) + v.val.fst
    exact Lp.coeFn_add _ _
  have hsumI : D.indicator ((u + v).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
      D.indicator (u.val.fst : PParabolic.Space n → ℝ) +
        D.indicator (v.val.fst : PParabolic.Space n → ℝ) := by
    filter_upwards [(ae_restrict_iff' hD.measurableSet).1 hsum] with x hx
    by_cases hxD : x ∈ D
    · change D.indicator ((u + v).val.fst : PParabolic.Space n → ℝ) x =
        D.indicator (u.val.fst : PParabolic.Space n → ℝ) x + D.indicator (v.val.fst : PParabolic.Space n → ℝ) x
      rw [indicator_of_mem hxD, indicator_of_mem hxD, indicator_of_mem hxD]
      exact hx hxD
    · change D.indicator ((u + v).val.fst : PParabolic.Space n → ℝ) x =
        D.indicator (u.val.fst : PParabolic.Space n → ℝ) x + D.indicator (v.val.fst : PParabolic.Space n → ℝ) x
      rw [indicator_of_notMem hxD, indicator_of_notMem hxD, indicator_of_notMem hxD]
      ring
  have hadd : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u + PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v).val.fst =ᵐ[volume]
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst +
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v).val.fst := by
    have hadd' : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u +
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v).val.fst =ᵐ[volume.restrict univ]
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst +
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v).val.fst := by
      change ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst +
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v).val.fst) =ᵐ[volume.restrict univ] _
      exact Lp.coeFn_add _ _
    simpa only [Measure.restrict_univ] using hadd'
  filter_upwards [hu.1, hv.1, hsumI, hadd] with x hu hv hs he
  calc
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u + PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v).val.fst x =
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst x +
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v).val.fst x := he
    _ = D.indicator (u.val.fst : PParabolic.Space n → ℝ) x +
          D.indicator (v.val.fst : PParabolic.Space n → ℝ) x :=
        congrArg₂ (fun a b : ℝ => a + b) hu hv
    _ = D.indicator ((u + v).val.fst : PParabolic.Space n → ℝ) x := hs.symm

private theorem globalZeroExtension_smul_value {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (c : ℝ) (u : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    (c • PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst =ᵐ[volume]
      D.indicator ((c • u).val.fst : PParabolic.Space n → ℝ) := by
  have hu := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD u
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u)).1 rfl
  have hsmul : (c • u).val.fst =ᵐ[volume.restrict D]
      c • (u.val.fst : PParabolic.Space n → ℝ) := by
    change (c • u.val.fst) =ᵐ[volume.restrict D]
      c • (u.val.fst : PParabolic.Space n → ℝ)
    exact Lp.coeFn_smul c (u.val.fst : Lp ℝ p.q (volume.restrict D))
  have hsmulI : D.indicator ((c • u).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume]
      c • D.indicator (u.val.fst : PParabolic.Space n → ℝ) := by
    filter_upwards [(ae_restrict_iff' hD.measurableSet).1 hsmul] with x hx
    by_cases hxD : x ∈ D
    · change D.indicator ((c • u).val.fst : PParabolic.Space n → ℝ) x =
        c • D.indicator (u.val.fst : PParabolic.Space n → ℝ) x
      rw [indicator_of_mem hxD, indicator_of_mem hxD]
      exact hx hxD
    · change D.indicator ((c • u).val.fst : PParabolic.Space n → ℝ) x =
        c • D.indicator (u.val.fst : PParabolic.Space n → ℝ) x
      rw [indicator_of_notMem hxD, indicator_of_notMem hxD]
      simp
  have hmul : (c • PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst =ᵐ[volume]
      c • (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst := by
    have hmul' : (c • PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst =ᵐ[volume.restrict univ]
        c • (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst := by
      change (c • (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst) =ᵐ[volume.restrict univ] _
      exact Lp.coeFn_smul c
        ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst : Lp ℝ p.q (volume.restrict univ))
    simpa only [Measure.restrict_univ] using hmul'
  filter_upwards [hu.1, hsmulI, hmul] with x hu hs he
  calc
    (c • PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst x =
        c • (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst x := he
    _ = c • D.indicator (u.val.fst : PParabolic.Space n → ℝ) x := by rw [hu]
    _ = D.indicator ((c • u).val.fst : PParabolic.Space n → ℝ) x := hs.symm

private def globalZeroExtensionLinearMap {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.FunctionSpaces.ZeroTraceClass p hD →ₗ[ℝ]
      PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) where
  toFun := PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD
  map_add' := by
    intro u v
    apply PParabolic.Sobolev.value_injective p isOpen_univ
    apply Lp.ext
    have hleft := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD (u + v)
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD (u + v))).1 rfl
    have hright := globalZeroExtension_add_value p hD u v
    have hEq : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD (u + v)).val.fst =ᵐ[volume]
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u + PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD v).val.fst := by
      filter_upwards [hleft.1, hright] with x hx hy
      exact hx.trans hy.symm
    simpa only [Measure.restrict_univ] using hEq
  map_smul' := by
    intro c u
    apply PParabolic.Sobolev.value_injective p isOpen_univ
    apply Lp.ext
    have hleft := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hD (c • u)
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD (c • u))).1 rfl
    have hright := globalZeroExtension_smul_value p hD c u
    have hEq : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD (c • u)).val.fst =ᵐ[volume]
        ((RingHom.id ℝ) c • PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u).val.fst := by
      filter_upwards [hleft.1, hright] with x hx hy
      exact hx.trans hy.symm
    simpa only [Measure.restrict_univ] using hEq

private def globalZeroExtensionCLM {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    PParabolic.FunctionSpaces.ZeroTraceClass p hD →L[ℝ]
      PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) :=
  LinearMap.mkContinuous (globalZeroExtensionLinearMap p hD) 1 (by
    intro u
    change ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hD u‖ ≤ 1 * ‖u‖
    rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.norm_zeroExtension]
    norm_num)

/-- The source compact potential has global spatial Sobolev profiles after its
actual zero-lateral trace is extended by zero. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_global_localSobolev {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : PParabolic.CapacityDatum n) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Set.univ
      (fun z : PParabolic.Space n × ℝ => if z.2 ≤ d.bottom then 0 else
        (PParabolic.euclideanBall d.radius).indicator
          (fun x => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
            (x,z.2)).toReal) z.1) := by
  classical
  let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z => if z.2 ≤ d.bottom then 0 else
    B.indicator (fun x => (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) (x,z.2)).toReal) z.1
  have hB : IsOpen B := PParabolic.Analysis.isOpen_euclideanBall d.radius
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hPweak := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).1
  have hPmeas : AEStronglyMeasurable P (volume.restrict Ω) := by
    have hEq : P =ᵐ[volume.restrict Ω]
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      have hx : z.1 ∈ B := hz.1
      have ht : d.bottom < z.2 := hz.2
      simp [P, ht, hx]
    exact hPweak.1.1.congr hEq.symm
  have hPzero : ∀ z, z.2 ≤ d.bottom → P z = 0 := by
    intro z hz
    simp [P, hz]
  have hPglobal : AEStronglyMeasurable P (volume : Measure (PParabolic.Space n × ℝ)) := by
    have hΩmeas : MeasurableSet Ω := hΩ.measurableSet
    have hInd : AEStronglyMeasurable (Ω.indicator P) (volume : Measure (PParabolic.Space n × ℝ)) :=
      (aestronglyMeasurable_indicator_iff hΩmeas).2 hPmeas
    have hEq : Ω.indicator P = P := by
      funext z
      by_cases hz : z ∈ Ω
      · simp [hz]
      · by_cases ht : z.2 ≤ d.bottom
        · simp [P, ht]
        · have hx : z.1 ∉ B := by
            intro hx
            exact hz ⟨hx, lt_of_not_ge ht⟩
          simp [P, ht, hx]
    rw [← hEq]
    exact hInd
  refine ⟨by simpa only [Measure.restrict_univ] using hPglobal, ?_⟩
  intro D hD s T hsT hcompact _hsubset
  have hDb : Bornology.IsBounded D :=
    hcompact.isBounded.subset subset_closure |>.fst_of_prod (nonempty_Ioo.mpr hsT)
  by_cases hT : T ≤ d.bottom
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · exact MemLp.zero
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht' : t ≤ d.bottom := by linarith [ht.2, hT]
      filter_upwards [Lp.coeFn_zero ℝ p.q (volume.restrict D)] with x hx
      simpa [P, ht'] using hx
  · have hbT : d.bottom < T := lt_of_not_ge hT
    obtain ⟨w, hwMem, hwValue⟩ :=
      PParabolic.Capacity.Internal.Necessity.compactPotential_zero_lateral_sobolev_trace hn p (Or.inr hp) d T hbT
    let E := Wiener.Necessity.globalZeroExtensionCLM p hB
    let W : ℝ → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) :=
      fun t => (Set.Ioo d.bottom T).indicator (fun t => E (w t)) t
    have hWmem0 : MemLp (fun t => E (w t)) p.q
        (volume.restrict (Ioo d.bottom T)) := E.comp_memLp' hwMem
    have hWmem : MemLp W p.q (volume.restrict (Ioo s T)) := by
      have hWhole : MemLp ((Ioo d.bottom T).indicator (fun t => E (w t))) p.q volume :=
        (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hWmem0
      change MemLp (fun t => (Ioo d.bottom T).indicator (fun t => E (w t)) t)
        p.q (volume.restrict (Ioo s T))
      exact hWhole.restrict (Ioo s T)
    refine ⟨fun t =>
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p isOpen_univ hD
        (Set.subset_univ D) (W t),
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p isOpen_univ hD
        (Set.subset_univ D)).comp_memLp' hWmem, ?_⟩
    have hwValueVol : ∀ᵐ t ∂volume,
        t ∈ Ioo d.bottom T →
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B]
            fun x => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle d) (x,t)).toReal :=
      (ae_restrict_iff' measurableSet_Ioo).1 hwValue
    have hwValueOnS : ∀ᵐ t ∂volume.restrict (Ioo s T),
        t ∈ Ioo d.bottom T →
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B]
            fun x => (PParabolic.balayage p d.radius d.bottom
              (PParabolic.Capacity.obstacle d) (x,t)).toReal := by
      apply (ae_restrict_iff' measurableSet_Ioo).2
      filter_upwards [hwValueVol] with t ht
      intro _
      exact ht
    filter_upwards [hwValueOnS, ae_restrict_mem measurableSet_Ioo] with t ht htime
    have htime' : t < T := htime.2
    by_cases hbt : d.bottom < t
    · have hprof := ht ⟨hbt, htime'⟩
      have hext := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension_eq_iff p hB (w t)
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.zeroExtension p hB (w t))).1 rfl
      have hprofVol : ∀ᵐ x ∂volume, x ∈ B →
          (w t).val.fst x =
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
              (x,t)).toReal := (ae_restrict_iff' hB.measurableSet).1 hprof
      have hglobalVal : (E (w t)).val.fst =ᵐ[volume]
          (fun x => P (x,t)) := by
        filter_upwards [hext.1, hprofVol] with x he hpv
        by_cases hx : x ∈ B
        · calc
            (E (w t)).val.fst x = B.indicator ((w t).val.fst : PParabolic.Space n → ℝ) x := he
            _ = (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
                (x,t)).toReal := by simpa only [Set.indicator_of_mem hx] using hpv hx
            _ = P (x,t) := by
              simp only [P, if_neg (not_le_of_gt hbt), indicator_of_mem hx]
        · calc
            (E (w t)).val.fst x = B.indicator ((w t).val.fst : PParabolic.Space n → ℝ) x := he
            _ = 0 := by simp [Set.indicator_of_notMem hx]
            _ = P (x,t) := by
              simp only [P, if_neg (not_le_of_gt hbt), indicator_of_notMem hx]
      have hrestrict : (E (w t)).val.fst =ᵐ[volume.restrict D]
          (fun x => P (x,t)) := by
        apply (ae_restrict_iff' hD.measurableSet).2
        filter_upwards [hglobalVal] with x hx _
        exact hx
      have hvalueW : ((W t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D]
          fun x => P (x,t) := by
        have hW : W t = E (w t) := by
          change (Ioo d.bottom T).indicator (fun τ => E (w τ)) t = E (w t)
          have htimeI : t ∈ Set.Ioo d.bottom T := ⟨hbt, htime'⟩
          simp only [indicator_of_mem htimeI]
        rw [hW]
        exact hrestrict
      exact (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae
        p isOpen_univ hD (Set.subset_univ D) (W t)).trans hvalueW
    · have htle : t ≤ d.bottom := le_of_not_gt hbt
      have hWzero : W t = 0 := by
        have hnot : t ∉ Ioo d.bottom T := by
          intro ht
          exact (not_lt_of_ge htle) ht.1
        simp [W, hnot]
      rw [hWzero]
      filter_upwards [Lp.coeFn_zero ℝ p.q (volume.restrict D)] with x hx
      simpa [P, htle] using hx

end Wiener.Necessity
end
