/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryDecay.Foundation
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Regularity.Degenerate.GeneralPositiveSetExpansion
public import PParabolic.Regularity.Degenerate.InitialTraceQuarterExpansion
public import PParabolic.Regularity.Hot.DyadicStage
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Singular.RawOscillationSource
public import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Regularity.Hot.OneStep
import PParabolic.Regularity.Singular.Comparison.OrderedLateral
import PParabolic.Equation.Weak.Trace.LocalPath
import PParabolic.Equation.Weak.Trace.Coherence
import PParabolic.Regularity.Singular.Mass.Restart
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import PParabolic.Regularity.Singular.OscillationExhaustion
public import PParabolic.Regularity.Singular.RawEnergyComparison
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

/-! Singular comparison evolution and lower clock for elliptic boundary decay. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution


/-- Weak comparison of an actual homogeneous zero-Dirichlet evolution with
an actual full-energy raw supersolution. The nonnegative raw value supplies the
lateral order; the original initial values supply the bottom order. -/
private theorem zeroDirichlet_le_raw_full_supersolution_of_initial_le
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {U : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hac : a < c)
    {v P : PParabolic.FunctionSpaces.Evolution.HPath D a c}
    {zv : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho}
    {dv d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) v zv dv)
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) U G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c U G)
    (hPr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val))
    (hGr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (x,t.val))
    (hU0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, 0 ≤ U y)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (PParabolic.FunctionSpaces.Evolution.initialTime hac) x ≤ P (PParabolic.FunctionSpaces.Evolution.initialTime hac) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ P t x := by
  have hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P.interior t x := by
    have hsec := (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hU0)
    filter_upwards [hsec,hPr] with t ht hPt
    filter_upwards [ht,hPt] with x hx hPx
    rw [hPx]
    exact hx
  obtain ⟨w,hw,hwH,hwG⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_zeroDirichlet_full_positivePart hp hv he hun
  have hwpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w t).scalarLp x := by
    filter_upwards [hwH] with t ht
    filter_upwards [(w t).toValueLp_ae hp,
      Lp.coeFn_posPart ((v-P).interior t-0)] with x hx hpos
    rw [← hx,ht,hpos]
    exact le_max_right _ _
  have hres := PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_full_energy_residual_nonneg hp hac he hraw hE hPr hGr w hw hwpos
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, (dv t-d t) (w t) ≤ 0 := by
    filter_upwards [hv.2.2.2.2,hwG,hres] with t hvEq hG hresT
    have hflux : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).gradientLp x))
        ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
          ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).gradientLp) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z t).val.snd) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [hG] with x hx
      rw [← inner_sub_left,hx]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right,Pi.zero_apply,le_refl]
    have hVeq := hvEq (w t)
    simp only [zero_mul,integral_zero] at hVeq
    change dv t (w t)-d t (w t) ≤ 0
    linarith only [hVeq,hresT,hflux]
  obtain ⟨_,hEtime⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hac (v-P) 0
    (hv.2.1.sub he.2.1) hw
    (hv.2.2.2.1.sub hp he.2.2.2 hv.2.1 he.2.1) hwH
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-P) (PParabolic.FunctionSpaces.Evolution.initialTime hac)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hi,Lp.coeFn_sub (v (PParabolic.FunctionSpaces.Evolution.initialTime hac)) (P (PParabolic.FunctionSpaces.Evolution.initialTime hac)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hs hz
    change (v (PParabolic.FunctionSpaces.Evolution.initialTime hac)-P (PParabolic.FunctionSpaces.Evolution.initialTime hac)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hs,hz]
    exact sub_nonpos.mpr hx
  intro t
  have hEt := hEtime (PParabolic.FunctionSpaces.Evolution.initialTime hac) t t.property.1
  rw [hzE,sub_zero] at hEt
  have hI : (∫ τ, (dv τ-d τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hac) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have he0 := le_antisymm (hEt.trans_le hI)
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((v-P) t) 0)
  have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [ho,Lp.coeFn_sub (v t) (P t),Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)]
    with x hx hsub hzero
  change (v t-P t) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hsub,hzero] at hx
  exact sub_nonpos.mp hx

/-- Positive-part energy decreases between every pair of actual energy slices. -/
private theorem raw_full_positivePartEnergy_antitone
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {U : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hac : a < c)
    {v P : PParabolic.FunctionSpaces.Evolution.HPath D a c}
    {zv : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho}
    {dv d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) v zv dv)
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) U G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c U G)
    (hPr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val))
    (hGr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (x,t.val))
    (hU0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c, 0 ≤ U y)
    : ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, s.val ≤ t.val →
      PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-P) t) 0 ≤ PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-P) s) 0 := by
  have hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P.interior t x := by
    have hsec := (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hU0)
    filter_upwards [hsec,hPr] with t ht hPt
    filter_upwards [ht,hPt] with x hx hPx
    rw [hPx]
    exact hx
  obtain ⟨w,hw,hwH,hwG⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_zeroDirichlet_full_positivePart hp hv he hun
  have hwpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w t).scalarLp x := by
    filter_upwards [hwH] with t ht
    filter_upwards [(w t).toValueLp_ae hp,
      Lp.coeFn_posPart ((v-P).interior t-0)] with x hx hpos
    rw [← hx,ht,hpos]
    exact le_max_right _ _
  have hres := PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_full_energy_residual_nonneg hp hac he hraw hE hPr hGr w hw hwpos
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, (dv t-d t) (w t) ≤ 0 := by
    filter_upwards [hv.2.2.2.2,hwG,hres] with t hvEq hG hresT
    have hflux : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).gradientLp x))
        ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
          ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).gradientLp) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z t).val.snd) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [hG] with x hx
      rw [← inner_sub_left,hx]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right,Pi.zero_apply,le_refl]
    have hVeq := hvEq (w t)
    simp only [zero_mul,integral_zero] at hVeq
    change dv t (w t)-d t (w t) ≤ 0
    linarith only [hVeq,hresT,hflux]
  obtain ⟨_,hEtime⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hac (v-P) 0
    (hv.2.1.sub he.2.1) hw
    (hv.2.2.2.1.sub hp he.2.2.2 hv.2.1 he.2.1) hwH
  intro s t hst
  have hEt := hEtime s t hst
  have hI : (∫ τ, (dv τ-d τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  exact sub_nonpos.mp (hEt.trans_le hI)

/-- Local source-energy witnesses and a continuous original L2 path suffice
for comparison from the actual initial time. Local witnesses are identified
with the original path before the initial-time limit is taken. -/
private theorem zeroDirichlet_le_raw_of_local_source_energy_paths
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {A D : Set (PParabolic.Space n)}
    {U : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    {T S : ℝ} (hT : 0 < T) (hTS : T < S)
    (hc : IsCompact (closure D)) (hDA : closure D ⊆ A)
    (hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp A 0 S U G)
    (hraw : PParabolic.IsWeakSupersolutionWith p (A ×ˢ Ioi 0) U G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D 0 T U G)
    (hU0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 T, 0 ≤ U y)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (hP : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val))
    {v0 : PParabolic.FunctionSpaces.ValueLp D} {v : PParabolic.FunctionSpaces.Evolution.HPath D 0 T}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hT v0 (fun _ _ _ => 0) v)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v0 x ≤ P (PParabolic.FunctionSpaces.Evolution.initialTime hT) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ P t x := by
  obtain ⟨zv,dv,hvw⟩ := hv.2
  let E : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → ℝ := fun t => PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v-P) t) 0
  have hEc : Continuous E := (PParabolic.Analysis.Internal.Analysis.continuous_positivePartEnergy 0).comp
    (v.continuous.sub P.continuous)
  have hinitial : E (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hi,Lp.coeFn_sub (v (PParabolic.FunctionSpaces.Evolution.initialTime hT)) (P (PParabolic.FunctionSpaces.Evolution.initialTime hT)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hsub hzero
    change (v (PParabolic.FunctionSpaces.Evolution.initialTime hT)-P (PParabolic.FunctionSpaces.Evolution.initialTime hT)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hsub,hzero,hv.1]
    exact sub_nonpos.mpr hx
  have hmono : ∀ (s : ℝ) (hs : 0 < s) (hsT : s < T)
      (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T), s ≤ t.val → E t ≤ E ⟨s,hs.le,hsT.le⟩ := by
    intro s hs hsT t hst
    obtain ⟨Q,z,d,he,hshare⟩ := hpaths D ho hb hc hDA s T hs hsT hTS
    have hQr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s T,
        (Q.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val) :=
      hshare.mono (fun _ ht => ht.1.symm)
    have hGr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s T,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (x,t.val) :=
      hshare.mono (fun _ ht => ht.2.symm)
    have hQeq : Q = PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath P hs.le := by
      apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw hsT Q _ hQr
      exact Eventually.of_forall (fun τ => hP (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartClosedTime hs.le (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)))
    have hraw' : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s T) U G :=
      PParabolic.IsWeakSupersolutionWith.restrict_open hraw
        (Set.prod_mono (subset_closure.trans hDA) (fun _ ht => hs.trans ht.1))
        (ho.prod isOpen_Ioo)
    have htimes : Ioo s T ⊆ Ioo (0:ℝ) T := fun _ ht => ⟨hs.trans ht.1,ht.2⟩
    have hEs := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) (Subset.rfl : D ⊆ D) htimes)
    have hnonneg := hU0.filter_mono (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
      (Subset.rfl : D ⊆ D) htimes))
    have hmon := raw_full_positivePartEnergy_antitone hp hsT
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_witness hvw hs.le) he hraw' hEs hQr hGr hnonneg
      (PParabolic.FunctionSpaces.Evolution.initialTime hsT) ⟨t.val,hst,t.property.2⟩ hst
    rw [hQeq] at hmon
    exact hmon
  intro t
  have hEt : E t = 0 := by
    by_cases ht0 : t.val = 0
    · have heq : t = PParabolic.FunctionSpaces.Evolution.initialTime hT := Subtype.ext ht0
      exact heq ▸ hinitial
    have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
    let s := fun j : ℕ => t.val/((j:ℝ)+2)
    have hs0 (j : ℕ) : 0 < s j := div_pos htpos (by positivity)
    have hst (j : ℕ) : s j < t.val := by
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < (j:ℝ)+2)).mpr
      nlinarith only [htpos,show (0:ℝ) ≤ (j:ℝ) from Nat.cast_nonneg j]
    have hsT (j : ℕ) : s j < T := (hst j).trans_le t.property.2
    have hsLim : Tendsto s atTop (𝓝 0) := by
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
    let q := fun j : ℕ => (⟨s j,(hs0 j).le,(hsT j).le⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T)
    have hqLim : Tendsto q atTop (𝓝 (PParabolic.FunctionSpaces.Evolution.initialTime hT)) :=
      tendsto_subtype_rng.mpr hsLim
    have hElim : Tendsto (fun j => E (q j)) atTop (𝓝 0) := by
      rw [← hinitial]
      exact (hEc.tendsto _).comp hqLim
    have hle : E t ≤ 0 := ge_of_tendsto hElim
      (Eventually.of_forall (fun j => hmono (s j) (hs0 j) (hsT j) t (hst j).le))
    exact le_antisymm hle (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hEt
  filter_upwards [ho,Lp.coeFn_sub (v t) (P t),Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)]
    with x hx hsub hzero
  change (v t-P t) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hsub,hzero] at hx
  exact sub_nonpos.mp hx

end Wiener.LocalEnergy.Singular

namespace Wiener.Comparison
open Wiener.Evolution

/-- Translation preserves the literal local boundary charts of a ball. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.hasLipschitzBoundary_centeredBall {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    PParabolic.Analysis.HasLipschitzBoundary (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) := by
  let e := Homeomorph.addRight (-x0)
  have he : e ⁻¹' PParabolic.euclideanBall R = PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R := by
    ext x
    change PParabolic.spatialLength (x + -x0) < R ↔ PParabolic.spatialLength (x-x0) < R
    rw [sub_eq_add_neg]
  intro x hx
  have hx' : x-x0 ∈ frontier (PParabolic.euclideanBall R) := by
    have hxf : x ∈ e ⁻¹' frontier (PParabolic.euclideanBall R) := by
      rw [e.preimage_frontier,he]
      exact hx
    change x + -x0 ∈ frontier (PParabolic.euclideanBall R) at hxf
    simpa only [sub_eq_add_neg] using hxf
  obtain ⟨ρ,hρ,e0,he0,K,g,hg,hg0,hchart⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR (x-x0) hx'
  refine ⟨ρ,hρ,e0,he0,K,g,hg,hg0,?_⟩
  intro y hy
  have hdiff : (y-x0)-(x-x0) = y-x := by abel
  have h := hchart (y-x0) (by simpa only [hdiff] using hy)
  simpa only [PParabolic.euclideanBall,PParabolic.Elliptic.Internal.Comparison.centeredBall,mem_ofPred_eq,hdiff] using h

/-- The source characteristic datum produces its genuine zero-boundary
homogeneous evolution on the actual centered comparison ball. -/
private theorem exists_centered_characteristic_evolution
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (x0 : PParabolic.Space n)
    (R M T : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (hT : 0 < T) :
    let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)
    ∃ (z0 : PParabolic.FunctionSpaces.ValueLp B) (z : PParabolic.FunctionSpaces.Evolution.HPath B 0 T),
      (z0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        (fun x => (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D).indicator (fun _ => M) x) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 (6*R))
        (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 (6*R)) hp hT z0 (fun _ _ _ => 0) z ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure B,
        0 ≤ z t x ∧ z t x ≤ M) ∧
      Integrable (fun x => z0 x) (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)) ∧
      (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x) =
        M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D)).toReal := by
  dsimp only
  let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)
  let S := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D
  have hSB : S ⊆ B := by
    intro x hx
    change PParabolic.spatialLength (x-x0) < 6*R
    have hxR : PParabolic.spatialLength (x-x0) < R := hx.1
    linarith only [hxR,hR]
  have hRB : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ⊆ B := by
    intro x hx
    change PParabolic.spatialLength (x-x0) < 6*R
    linarith only [show PParabolic.spatialLength (x-x0) < R from hx,hR]
  have hS : MeasurableSet S := (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 R).measurableSet.diff hD.measurableSet
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure B) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 (6*R)).measure_lt_top.ne
  have hconst : MemLp (fun _ : PParabolic.Space n => M) 2 (PParabolic.FunctionSpaces.spatialMeasure B) := memLp_const M
  let H := hconst.toLp (fun _ : PParabolic.Space n => M)
  have hH : (H : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] (fun _ => M) := hconst.coeFn_toLp
  have hbH : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure B, 0 ≤ H x ∧ H x ≤ M :=
    hH.mono (fun x hx => hx.symm ▸ And.intro hM (le_refl M))
  obtain ⟨z0,z,hval,_hz0,_hs0,_hi0,hz,hbound,hiz0,_hiH,_hmass⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.exists_supported_homogeneous_evolution hn p
      (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 (6*R)) (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 (6*R))
      (PParabolic.Elliptic.Internal.Comparison.hasLipschitzBoundary_centeredBall x0 (mul_pos (by norm_num) hR))
      hS hSB 0 T hT hp H hM hbH
  have hval' : (z0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B] S.indicator (fun _ => M) := by
    apply hval.trans
    filter_upwards [hH] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS,indicator_of_mem hxS,hx]
    · rw [indicator_of_notMem hxS,indicator_of_notMem hxS]
  have hμ : volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) ≤ PParabolic.FunctionSpaces.spatialMeasure B :=
    Measure.restrict_mono hRB le_rfl
  refine ⟨z0,z,hval',hz,hbound,hiz0.mono_measure hμ,?_⟩
  rw [integral_congr_ae (hval'.filter_mono (ae_mono hμ)),integral_indicator hS]
  change (∫ x, M ∂(volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).restrict S) = _
  rw [Measure.restrict_restrict_of_subset (show S ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R from sdiff_subset)]
  simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul]
  exact mul_comm _ _

end Wiener.Comparison

namespace Wiener.Comparison
private theorem exists_elliptic_singular_comparison_evolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (ν : ℝ) (hν : 0 < ν)
    (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hdata : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G)
    (hp2 : p.val < 2) (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0)
    (hM : 0 < PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r) (T : ℝ) (hT : 0 < T) :
    let R := r/12
    let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)
    ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
    ∃ (z0 : PParabolic.FunctionSpaces.ValueLp B) (z : PParabolic.FunctionSpaces.Evolution.HPath B 0 T),
      (z0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        (fun x => (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D).indicator (fun _ => M) x) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 (6*R))
        (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 (6*R)) hpE hT z0 (fun _ _ _ => 0) z ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure B,
        0 ≤ z t x ∧ z t x ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t.val)) ∧
      Integrable (fun x => z0 x) (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)) ∧
      ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal ≤ ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x := by
  have hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val :=
    (hp.resolve_right (not_lt_of_ge hp2.le)).1
  have hpE' := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  dsimp only
  let R := r/12
  let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)
  have hstage3 :
    (    ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
    let V := PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M
    (M = 0 → PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/12) = 0) ∧
    PParabolic.IsWeakSupersolutionWith p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0)
      V (fun z => -D.indicator G z.1) ∧
    (∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0), 0 ≤ V z) ∧
    (∀ T : ℝ, 0 < T → MemLp V ∞ (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T))) ∧
    (∃ v : ℝ → Lp ℝ 2 (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)), Continuous v ∧
      ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)] (fun x => V (x,t))) ∧
    (∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D, V (x,0) = M) ∧
    ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)) ≤
      volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D)) ∧
    (    ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpE
      (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) 0 (T+1) (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M)
      (fun z => -D.indicator G z.1) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < r →
      MemLp (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
        (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) ∧
      Tendsto (fun t => eLpNorm (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t) -
        PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
          (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (T+1)) (𝓝 0)) := by
    exact ⟨PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_affine_energy_step hn p hp ν hν D x0 r0 F w G hdata r hr hrr,
      PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_source_energy_paths hn p hp ν hν D x0 r0 F w G hdata r hr hrr
        hpE (T+1) (by linarith only [hT])⟩
  obtain ⟨⟨M,hMe,haff⟩,M',hM'e,hpaths,_htrace⟩ := hstage3
  have hMM : M'=M := EReal.coe_injective (hM'e.trans hMe.symm)
  subst M'
  dsimp only at haff
  obtain ⟨_hzero,hraw,hV0,_hVbd,⟨vL2,hvL2,hvraw⟩,_hext,_hdens⟩ := haff
  have hMpos : 0 < M := by
    have h := hM
    rw [← hMe] at h
    exact EReal.coe_lt_coe_iff.mp h
  have hR : 0 < R := div_pos hr (by norm_num)
  have h6Rr : 6*R < r := by dsimp only [R]; linarith only [hr]
  have hBR : B ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
    intro x hx
    exact (show PParabolic.spatialLength (x-x0) < 6*R from hx).trans h6Rr
  have hBRclosure : closure B ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
    have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-x0)) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,Function.comp_def,Pi.sub_apply,id_eq,PParabolic.HilbertVec.ofVecL_apply]
        using ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
    have hcl : closure B ⊆ {x | PParabolic.spatialLength (x-x0) ≤ 6*R} :=
      closure_minimal (fun x (hx : x ∈ B) =>
        show PParabolic.spatialLength (x-x0) ≤ 6*R from hx.le) (isClosed_le hc continuous_const)
    exact fun x hx => (hcl hx).trans_lt h6Rr
  obtain ⟨hD,hLip,hx0,hr0,hF,hdens,hw,ht,hpos,hbd⟩ := hdata
  obtain ⟨z0,z,hz0,hz,hzbd,hzi,hmass⟩ := exists_centered_characteristic_evolution hn p hpE'
    D hD x0 R M T hR hMpos.le hT
  let P : PParabolic.FunctionSpaces.Evolution.HPath B 0 T :=
    ⟨fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hBR (vL2 t.val),
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hBR).continuous.comp
        (hvL2.comp continuous_subtype_val)⟩
  have hP : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
        fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t.val) := by
    intro t
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hBR _).trans
      ((hvraw t.val).filter_mono (ae_mono (Measure.restrict_mono hBR le_rfl)))
  have hSob := (PParabolic.Elliptic.Internal.Comparison.local_zero_trace_zero_extension_sobolev p D hD x0 r0 w G hw.1 ht)
    (6*R) (mul_pos (by norm_num) hR) (h6Rr.trans hrr)
  simp only [univ_inter] at hSob
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B 0 T (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M)
      (fun y => -D.indicator G y.1) := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy p B
    (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 (6*R)) (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 (6*R))
    (D.indicator w) (D.indicator G) hSob.1 hSob.2.1 hSob.2.2 M F T
  have hV0B : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B 0 T,
      0 ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M y := by
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B 0 T ≤
        volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.volume_eq_prod,← Measure.prod_restrict]
      exact Measure.prod_mono (Measure.restrict_mono hBR le_rfl)
        (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    exact hV0.filter_mono (ae_mono hμ)
  have hupper : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure B, D.indicator w x ≤ M := by
    have hsup : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
        ((D.indicator w x : ℝ) : EReal) ≤ PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r := ae_le_essSup
    filter_upwards [hsup.filter_mono (ae_mono (Measure.restrict_mono hBR le_rfl))] with x hx
    exact EReal.coe_le_coe_iff.mp (hx.trans_eq hMe.symm)
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure B, z0 x ≤ P (PParabolic.FunctionSpaces.Evolution.initialTime hT) x := by
    filter_upwards [hz0,hP (PParabolic.FunctionSpaces.Evolution.initialTime hT),hupper] with x hx hPx hux
    rw [hx,hPx]
    change (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D).indicator (fun _ => M) x ≤
      PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)
    by_cases hxS : x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D
    · rw [indicator_of_mem hxS]
      simp only [PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution,indicator_of_notMem hxS.2,mul_zero,add_zero,sub_zero]
      exact le_rfl
    · rw [indicator_of_notMem hxS]
      simpa only [PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution,mul_zero,add_zero] using sub_nonneg.mpr hux
  have horder := LocalEnergy.Singular.zeroDirichlet_le_raw_of_local_source_energy_paths hpE' hT
    (by linarith only [] : T < T+1) (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 (6*R)).isCompact_closure
    hBRclosure hpaths hraw hE hV0B P hP hz hinit
  have hmasslower : ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal ≤
      ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x := by
    have hdensity := hdens R hR (by dsimp only [R]; linarith only [hr,hrr])
    have hfinite : volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D) ≠ ⊤ :=
      (measure_mono sdiff_subset).trans_lt (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 R).measure_lt_top |>.ne
    have hd := ENNReal.toReal_mono hfinite hdensity
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hν.le] at hd
    rw [hmass]
    nlinarith only [mul_le_mul_of_nonneg_left hd hMpos.le]
  refine ⟨M,hMe,z0,z,hz0,hz,?_,hzi,hmasslower⟩
  intro t
  filter_upwards [hzbd t,horder t,hP t] with x hx hox hPx
  exact ⟨hx.1,hox.trans_eq hPx⟩

end Wiener.Comparison

namespace Wiener.Comparison
open Wiener.Evolution
open Wiener.LocalEnergy

private theorem centeredBall_affine_one_preimage {n : ℕ} (x0 : PParabolic.Space n) (L : ℝ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 ⁻¹' PParabolic.Elliptic.Internal.Comparison.centeredBall x0 L = PParabolic.euclideanBall L := by
  ext x
  change PParabolic.spatialLength ((x0+1 • x)-x0) < L ↔ PParabolic.spatialLength x < L
  simp only [one_smul,add_sub_cancel_left]

private theorem euclideanBall_affine_neg_one_preimage {n : ℕ} (x0 : PParabolic.Space n) (L : ℝ) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-x0) 1 ⁻¹' PParabolic.euclideanBall L = PParabolic.Elliptic.Internal.Comparison.centeredBall x0 L := by
  ext x
  change PParabolic.spatialLength (-x0+1 • x) < L ↔ PParabolic.spatialLength (x-x0) < L
  rw [one_smul,neg_add_eq_sub]

/-- The translation pullback with an explicitly identified target set. -/
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_translation_dirichlet_pullback_to {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) {D U : Set (PParabolic.Space n)}
    (hoD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hoU : IsOpen U) (hbU : Bornology.IsBounded U)
    (hset : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 ⁻¹' D = U) :
    ∃ A : PParabolic.FunctionSpaces.DirichletSpace hn p hoD hbD →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p hoU hbU,
      ∀ z, ((A z).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        (fun x => z.scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x)) ∧
        ((A z).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
        (fun x => z.gradientLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x)) := by
  subst U
  simpa only [one_smul] using PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_dirichlet_pullback hn p x0
    zero_lt_one D hoD hbD hbU

/-- Spatial translation transports the original zero-boundary evolution,
including its actual initial value and all closed time slices. -/
private theorem exists_centered_evolution_pullback {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (x0 : PParabolic.Space n) (L T : ℝ) (hT : 0 < T)
    (v0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 L)) (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 L) 0 T)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 L)
      (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 L) hp hT v0 (fun _ _ _ => 0) v) :
    ∃ (q0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) L))
      (q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) L) 0 T),
      (q0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
        (fun x => v0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, (q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)]
        (fun x => v t (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x))) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
        hp hT q0 (fun _ _ _ => 0) q := by
  let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 L
  let C := PParabolic.euclideanBall (n := n) L
  let hoB := PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 L
  let hbB := PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 L
  let hoC := PParabolic.Analysis.isOpen_euclideanBall (n := n) L
  let hbC := PParabolic.Analysis.isBounded_euclideanBall (n := n) L
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 ⁻¹' B = C := centeredBall_affine_one_preimage x0 L
  have hinv : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-x0) 1 ⁻¹' C = B := euclideanBall_affine_neg_one_preimage x0 L
  have hFex := PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_value_pullback x0 zero_lt_one B
  rw [hpre] at hFex
  obtain ⟨F,hF,_hFnorm⟩ := hFex
  obtain ⟨A,hA⟩ := PParabolic.Elliptic.Internal.Comparison.exists_translation_dirichlet_pullback_to hn p x0 hoB hbB hoC hbC hpre
  obtain ⟨Btest,hBtest⟩ := PParabolic.Elliptic.Internal.Comparison.exists_translation_dirichlet_pullback_to hn p (-x0) hoC hbC hoB hbB hinv
  have hback (x : PParabolic.Space n) : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-x0) 1 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x) = x := by
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace,one_smul,neg_add_cancel_left]
  have hae {P : PParabolic.Space n → Prop} (h : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure B, P x) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure C, P (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x) := by
    simpa only [hpre] using (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 zero_lt_one B P).mpr h
  have hpair (u : PParabolic.FunctionSpaces.ValueLp B) (φ : PParabolic.FunctionSpaces.DirichletSpace hn p hoC hbC) :
      inner ℝ (F u) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := φ) hp)) = inner ℝ u ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Btest φ)) hp)) := by
    rw [L2.inner_def,L2.inner_def]
    calc
      _ = ∫ x, inner ℝ (u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x))
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Btest φ)) hp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x))) ∂PParabolic.FunctionSpaces.spatialMeasure C := by
        apply integral_congr_ae
        filter_upwards [hF u,φ.toValueLp_ae hp,hae ((Btest φ).toValueLp_ae hp),
          hae (hBtest φ).1] with x hFx hφ hBx hBφ
        rw [hFx,hφ,hBx,hBφ,hback]
      _ = _ := by
        simpa only [hpre,one_pow,inv_one,one_mul] using
          PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace x0 zero_lt_one B
            (fun x => inner ℝ (u x) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (Btest φ)) hp x)))
  have hflux (w : PParabolic.FunctionSpaces.DirichletSpace hn p hoB hbB) (φ : PParabolic.FunctionSpaces.DirichletSpace hn p hoC hbC) :
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((A w).gradientLp x)) (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure C) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (w.gradientLp x)) ((Btest φ).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure B := by
    calc
      _ = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (w.gradientLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x)))
          ((Btest φ).gradientLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x)) ∂PParabolic.FunctionSpaces.spatialMeasure C := by
        apply integral_congr_ae
        filter_upwards [(hA w).2,hae (hBtest φ).2] with x hAx hBx
        rw [hAx,hBx,hback]
      _ = _ := by
        simpa only [hpre,one_pow,inv_one,one_mul] using
          PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace x0 zero_lt_one B
            (fun x => inner ℝ (PParabolic.Equation.pFlux p (w.gradientLp x)) ((Btest φ).gradientLp x))
  obtain ⟨zv,dv,hvw⟩ := hv.2
  let q : PParabolic.FunctionSpaces.Evolution.HPath C 0 T := ⟨fun t => F (v t),F.continuous.comp v.continuous⟩
  let zd := fun t => A (zv t)
  let K : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoB hbB →L[ℝ] PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoC hbC :=
    (ContinuousLinearMap.compL ℝ _ _ ℝ).flip Btest
  let dd := fun t => K (dv t)
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (zd t)) hp) = q.interior t := by
    filter_upwards [hvw.2.2.1] with t ht
    apply Lp.ext
    filter_upwards [(A (zv t)).toValueLp_ae hp,(hA (zv t)).1,hF (v.interior t),
      hae ((zv t).toValueLp_ae hp)] with x hJ hAx hFx hzx
    change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (A (zv t))) hp x) = F (v.interior t) x
    rw [hJ,hAx,hFx,← hzx,ht]
  have hder : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hoC hbC hp q dd := by
    intro φ θ hθ hcθ hsθ
    change (∫ t, inner ℝ (F (v.interior t)) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := φ) hp))*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T) = _
    simp_rw [hpair]
    exact hvw.2.2.2.1 (Btest φ) θ hθ hcθ hsθ
  have heq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, ∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p hoC hbC,
      dd t φ + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zd t).gradientLp x)) (φ.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure C) = ∫ x, (0:ℝ)*((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := φ) hp x)) ∂PParabolic.FunctionSpaces.spatialMeasure C := by
    filter_upwards [hvw.2.2.2.2] with t ht
    intro φ
    change dv t (Btest φ)+(∫ x, inner ℝ (PParabolic.Equation.pFlux p ((A (zv t)).gradientLp x))
      (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure C) = _
    rw [hflux]
    simpa only [zero_mul,integral_zero] using ht (Btest φ)
  refine ⟨F v0,q,hF v0,fun t => hF (v t),?_,zd,dd,
    A.comp_memLp' hvw.1,K.comp_memLp' hvw.2.1,hshare,hder,heq⟩
  change F (v (PParabolic.FunctionSpaces.Evolution.initialTime hT)) = F v0
  rw [hv.1]

/-- The energy lower constants can be chosen independently of the spatial
center. -/
private theorem exists_centered_energy_lower_constants {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ (x0 : PParabolic.Space n) (R T M : ℝ) (_hR : 0 < R) (hT : 0 < T)
      (z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R))) (z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)), 0 ≤ z0 x ∧ z0 x ≤ M) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)), x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R → z0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 (6*R)) (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 (6*R))
        (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) hT z0 (fun _ _ _ => 0) z →
      0 < (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
        t.val ≤ cStar*R^(p.val-(n:ℝ)*(2-p.val))*(∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x)^(2-p.val) →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R),
          c*(t.val/R^p.val)^(1/(2-p.val)) ≤ z t x := by
  obtain ⟨cStar,c,hcStar,hc,hlower⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_energy_lower_constants n hn p hpLow hp2
  refine ⟨cStar,c,hcStar,hc,?_⟩
  intro x0 R T M hR hT z0 z hbound hsupport hz hmass t ht hclock
  let hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  obtain ⟨q0,q,hq0,hq,hqs⟩ := exists_centered_evolution_pullback hn p hp x0 (6*R) T hT z0 z hz
  have hpre := centeredBall_affine_one_preimage x0 (6*R)
  have hae {P : PParabolic.Space n → Prop}
      (h : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)), P x) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), P (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x) := by
    simpa only [hpre] using (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 zero_lt_one (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)) P).mpr h
  have hqb : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ q0 x ∧ q0 x ≤ M := by
    filter_upwards [hq0,hae hbound] with x hx hxb
    rw [hx]
    exact hxb
  have hqsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), x ∉ PParabolic.euclideanBall R → q0 x = 0 := by
    filter_upwards [hq0,hae hsupport] with x hx hxs hxR
    rw [hx]
    apply hxs
    intro hin
    have hmem : x ∈ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 ⁻¹' PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R := hin
    rw [centeredBall_affine_one_preimage] at hmem
    exact hxR hmem
  have hsmall : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (6*R) := by
    intro x hx
    change PParabolic.spatialLength x < 6*R
    linarith only [show PParabolic.spatialLength x < R from hx,hR]
  have hμ : PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) ≤ PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)) :=
    Measure.restrict_mono hsmall le_rfl
  have hmassEq : (∫ x in PParabolic.euclideanBall R, q0 x) = ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x := by
    rw [integral_congr_ae (hq0.filter_mono (ae_mono hμ))]
    simpa only [centeredBall_affine_one_preimage,one_pow,inv_one,one_mul] using
      PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace x0 zero_lt_one (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) (fun x => z0 x)
  have hlow := hlower R T M hR hT q0 q hqb hqsupport hqs (hmassEq.symm ▸ hmass)
    t ht (hmassEq.symm ▸ hclock)
  have hlowq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      c*(t.val/R^p.val)^(1/(2-p.val)) ≤ q t x := by
    have hess : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        essInf (fun x => (q t x : EReal)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤ (q t x : EReal) := ae_essInf_le
    filter_upwards [hess] with x hx
    exact EReal.coe_le_coe_iff.mp (hlow.trans hx)
  apply (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 zero_lt_one (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)
    (fun x => c*(t.val/R^p.val)^(1/(2-p.val)) ≤ z t x)).mp
  have htrans : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      c*(t.val/R^p.val)^(1/(2-p.val)) ≤ z t (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 x) := by
    filter_upwards [hlowq,(hq t).filter_mono (ae_mono hμ)] with x hx hqx
    exact hx.trans_eq hqx
  simpa only [centeredBall_affine_one_preimage] using htrans

end Wiener.Comparison

namespace Wiener.Comparison

theorem _root_.PParabolic.Elliptic.Internal.Comparison.centeredBall_volume_toReal {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal =
      R^(n:ℝ)*(volume (PParabolic.euclideanBall (n := n) 1)).toReal := by
  simpa only [Real.rpow_natCast,PParabolic.Elliptic.Internal.Comparison.centeredBall,PParabolic.FunctionSpaces.quantitativePhysicalBall] using
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal x0 hR

/-- Exact algebra and uniform constants of the singular elliptic clock. -/
private theorem exists_elliptic_singular_clock_scalars {n : ℕ} (p : PParabolic.Exponent) (hp2 : p.val < 2)
    (cStar c ν : ℝ) (hcStar : 0 < cStar) (hc : 0 < c) (hν : 0 < ν) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ (x0 : PParabolic.Space n) (r M : ℝ), 0 < r → 0 < M →
      let R := r/12
      let lam := p.val-(n:ℝ)*(2-p.val)
      let τ := (1/2:ℝ)*cStar*R^lam*(ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal)^(2-p.val)
      0 < τ ∧ τ ≤ a*M^(2-p.val)*r^p.val ∧ lam+(n:ℝ)*(2-p.val) = p.val ∧
        c*(τ/R^p.val)^(1/(2-p.val)) = b*M := by
  let β := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  have hβ : 0 < β := ENNReal.toReal_pos
    (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num : (0:ℝ) < 1)).ne'
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 1).ne
  let κ := (1/2:ℝ)*cStar*(ν*β)^(2-p.val)
  have hκ : 0 < κ := mul_pos (mul_pos (by norm_num) hcStar)
    (Real.rpow_pos_of_pos (mul_pos hν hβ) _)
  let a := κ/(12:ℝ)^p.val
  let b := c*κ^(1/(2-p.val))
  have ha : 0 < a := div_pos hκ (Real.rpow_pos_of_pos (by norm_num) _)
  have hb : 0 < b := mul_pos hc (Real.rpow_pos_of_pos hκ _)
  refine ⟨a,b,ha,hb,?_⟩
  intro x0 r M hr hM
  dsimp only
  let R := r/12
  let lam := p.val-(n:ℝ)*(2-p.val)
  let τ := (1/2:ℝ)*cStar*R^lam*(ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal)^(2-p.val)
  have hR : 0 < R := div_pos hr (by norm_num)
  have hvol := PParabolic.Elliptic.Internal.Comparison.centeredBall_volume_toReal x0 hR
  have hτform : τ = κ*M^(2-p.val)*R^p.val := by
    dsimp only [τ,κ,lam]
    rw [hvol]
    have hbase : ν*M*(R^(n:ℝ)*β) = (ν*β)*M*R^(n:ℝ) := by ring
    rw [hbase,Real.mul_rpow (mul_nonneg (mul_pos hν hβ).le hM.le)
      (Real.rpow_nonneg hR.le _),Real.mul_rpow (mul_pos hν hβ).le hM.le,
      ← Real.rpow_mul hR.le]
    calc
      _ = ((1/2:ℝ)*cStar*(ν*β)^(2-p.val)*M^(2-p.val))*
          (R^(p.val-(n:ℝ)*(2-p.val))*R^((n:ℝ)*(2-p.val))) := by ring
      _ = _ := by rw [← Real.rpow_add hR]; congr 2; ring
  have hτpos : 0 < τ := by rw [hτform]; positivity
  have hclock : τ = a*M^(2-p.val)*r^p.val := by
    rw [hτform]
    dsimp only [a,R]
    rw [Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 12)]
    ring
  have hidentity : c*(τ/R^p.val)^(1/(2-p.val)) = b*M := by
    have hquot : τ/R^p.val = κ*M^(2-p.val) := by
      rw [hτform]
      exact mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hR _).ne'
    rw [hquot,Real.mul_rpow hκ.le (Real.rpow_nonneg hM.le _),← Real.rpow_mul hM.le]
    rw [show (2-p.val)*(1/(2-p.val)) = 1 by field_simp [(sub_pos.mpr hp2).ne']]
    rw [Real.rpow_one]
    exact (mul_assoc _ _ _).symm
  exact ⟨hτpos,hclock.le,by ring,hidentity⟩

end Wiener.Comparison

namespace Wiener.Comparison
theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_elliptic_singular_positivity_clock {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ ν : ℝ, 0 < ν → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
      (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
      ∀ r : ℝ, 0 < r → r < r0 → 0 < PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r →
        let R := r/12
        ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
        let lam := p.val-(n:ℝ)*(2-p.val)
        let τ := (1/2:ℝ)*cStar*R^lam*(ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal)^(2-p.val)
        0 < τ ∧ τ ≤ a*M^(2-p.val)*r^p.val ∧ lam+(n:ℝ)*(2-p.val) = p.val ∧
        c*(τ/R^p.val)^(1/(2-p.val)) = b*M ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R),
          b*M ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,τ)) ∧
        ∀ (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (T : ℝ) (hT : 0 < T), τ < T →
          let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)
          ∃ (z0 : PParabolic.FunctionSpaces.ValueLp B) (z : PParabolic.FunctionSpaces.Evolution.HPath B 0 T),
            (z0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
              (fun x => (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D).indicator (fun _ => M) x) ∧
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 (6*R))
              (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 (6*R)) hpE hT z0 (fun _ _ _ => 0) z ∧
            ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal ≤ ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x ∧
            τ ≤ cStar*R^lam*(∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x)^(2-p.val) ∧
            ∃ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, t.val = τ ∧
              (∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R),
                c*(τ/R^p.val)^(1/(2-p.val)) ≤ z t x ∧
                z t x ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,τ)) := by
  obtain ⟨cStar,c,hcStar,hc,hlower⟩ := Wiener.Comparison.exists_centered_energy_lower_constants hn p hpLow hp2
  refine ⟨cStar,c,hcStar,hc,?_⟩
  intro ν hν
  obtain ⟨a,b,ha,hb,hscalars⟩ := Wiener.Comparison.exists_elliptic_singular_clock_scalars p hp2 cStar c ν hcStar hc hν
  refine ⟨a,b,ha,hb,?_⟩
  intro D x0 r0 F w G hdata r hr hrr hmax
  dsimp only
  let R := r/12
  obtain ⟨M,hMe,_hM0⟩ := PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source hn p ν hν D x0 r0 F w G
    hdata r hr hrr
  have hMpos : 0 < M := by
    have h := hmax
    rw [← hMe] at h
    exact EReal.coe_lt_coe_iff.mp h
  let lam := p.val-(n:ℝ)*(2-p.val)
  let τ := (1/2:ℝ)*cStar*R^lam*(ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal)^(2-p.val)
  have hscalar := hscalars x0 r M hr hMpos
  change 0 < τ ∧ τ ≤ a*M^(2-p.val)*r^p.val ∧ lam+(n:ℝ)*(2-p.val) = p.val ∧
    c*(τ/R^p.val)^(1/(2-p.val)) = b*M at hscalar
  obtain ⟨hτ,hτbound,hlam,hscale⟩ := hscalar
  have hR : 0 < R := div_pos hr (by norm_num)
  have hβ : 0 < (volume (PParabolic.euclideanBall (n := n) 1)).toReal := ENNReal.toReal_pos
    (PParabolic.Regularity.LocalEnergy.Moser.volume_euclideanBall_pos (by norm_num : (0:ℝ) < 1)).ne'
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.volume_euclideanBall_lt_top 1).ne
  have hvol : 0 < (volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal := by
    rw [PParabolic.Elliptic.Internal.Comparison.centeredBall_volume_toReal x0 hR]
    exact mul_pos (Real.rpow_pos_of_pos hR _) hβ
  have hbase : 0 < ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal :=
    mul_pos (mul_pos hν hMpos) hvol
  have hgain : ∀ (hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (T : ℝ) (hT : 0 < T), τ < T →
      let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)
      ∃ (z0 : PParabolic.FunctionSpaces.ValueLp B) (z : PParabolic.FunctionSpaces.Evolution.HPath B 0 T),
        (z0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure B]
          (fun x => (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D).indicator (fun _ => M) x) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 (6*R))
          (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 (6*R)) hpE hT z0 (fun _ _ _ => 0) z ∧
        ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal ≤ ∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x ∧
        τ ≤ cStar*R^lam*(∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x)^(2-p.val) ∧
        ∃ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, t.val = τ ∧
          (∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R),
            c*(τ/R^p.val)^(1/(2-p.val)) ≤ z t x ∧
            z t x ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,τ)) := by
    intro hpE T hT hτT
    obtain ⟨M',hM'e,z0,z,hz0,hz,horder,_hzi,hmass⟩ :=
      Wiener.Comparison.exists_elliptic_singular_comparison_evolution hn p (Or.inl ⟨hpLow,hp2⟩) ν hν
        D x0 r0 F w G hdata hp2 hpE r hr hrr hmax T hT
    have hMM : M'=M := EReal.coe_injective (hM'e.trans hMe.symm)
    subst M'
    have hmasspos : 0 < (∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x) := hbase.trans_le hmass
    have hmassClock : τ ≤ cStar*R^lam*(∫ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, z0 x)^(2-p.val) := by
      have hfac : 0 < cStar*R^lam := mul_pos hcStar (Real.rpow_pos_of_pos hR _)
      have hpow := Real.rpow_le_rpow hbase.le hmass (sub_pos.mpr hp2).le
      have hval : 0 < cStar*R^lam*(ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal)^(2-p.val) :=
        mul_pos hfac (Real.rpow_pos_of_pos hbase _)
      calc
        τ ≤ cStar*R^lam*(ν*M*(volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R)).toReal)^(2-p.val) := by
          dsimp only [τ]
          nlinarith only [hval]
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow hfac.le
    have hzbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)), 0 ≤ z0 x ∧ z0 x ≤ M := by
      filter_upwards [hz0] with x hx
      rw [hx]
      by_cases hxs : x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D
      · rw [indicator_of_mem hxs]; exact ⟨hMpos.le,le_rfl⟩
      · rw [indicator_of_notMem hxs]; exact ⟨le_rfl,hMpos.le⟩
    have hzsupport : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R)), x ∉ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R → z0 x = 0 := by
      filter_upwards [hz0] with x hx hxR
      rw [hx]
      exact indicator_of_notMem (s := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D)
        (fun h => hxR h.1) (fun _ => M)
    let t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := ⟨τ,hτ.le,hτT.le⟩
    have hl := hlower x0 R T M hR hT z0 z hzbound hzsupport hz hmasspos t hτ hmassClock
    have hsmall : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (6*R) := by
      intro x hx
      change PParabolic.spatialLength (x-x0) < 6*R
      linarith only [show PParabolic.spatialLength (x-x0) < R from hx,hR]
    have hboth : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R),
        c*(τ/R^p.val)^(1/(2-p.val)) ≤ z t x ∧
        z t x ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,τ) := by
      filter_upwards [hl,(horder t).filter_mono (ae_mono (Measure.restrict_mono hsmall le_rfl))]
        with x hx hux
      exact ⟨hx,hux.2⟩
    exact ⟨z0,z,hz0,hz,hmass,hmassClock,t,rfl,hboth⟩
  have hVlower : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R),
      b*M ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,τ) := by
    obtain ⟨_z0,_z,_hz0,_hz,_hmass,_hclock,_t,_ht,hboth⟩ :=
      hgain (PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow) (τ+1)
        (by linarith only [hτ]) (by linarith only [])
    filter_upwards [hboth] with x hx
    rw [← hscale]
    exact hx.1.trans hx.2
  exact ⟨M,hMe,hτ,hτbound,hlam,hscale,hVlower,hgain⟩

end Wiener.Comparison
