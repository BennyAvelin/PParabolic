/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Testing.Range
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Backward Steklov averages in the original Bochner spaces.
 -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The literal backward mean over `(t-h,t]`. -/
@[expose] def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (h : ℝ) (f : ℝ → X) (t : ℝ) : X :=
  h⁻¹ • ∫ s in Ioc 0 h, f (t-s)

omit [CompleteSpace X] in
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected (h : ℝ) (f : ℝ → X) (t : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t = PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (-r)) (-t) := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage PParabolic.Analysis.Internal.movingTimeAverage
  congr 2
  funext s
  congr 1
  ring


omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- Every backward window is genuinely Bochner integrable. -/
private theorem integrableOn_backwardTimeAverage (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) (h t : ℝ) :
    IntegrableOn (fun s => f (t-s)) (Ioc 0 h) := by
  have hr := hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hi := PParabolic.Analysis.Internal.integrableOn_movingTimeAverage p hr h (-t)
  convert hi using 1
  funext s
  congr 1
  ring

omit [CompleteSpace X] in
/-- Backward averaging commutes with the original full difference. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_sub (p : PParabolic.Exponent) {f g : ℝ → X}
    (hf : MemLp f p.q volume) (hg : MemLp g p.q volume) (h t : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun r => f r-g r) t =
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t-PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h g t := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage
  rw [integral_sub (Wiener.LocalEnergy.Weak.Testing.integrableOn_backwardTimeAverage p hf h t)
    (Wiener.LocalEnergy.Weak.Testing.integrableOn_backwardTimeAverage p hg h t),smul_sub]

omit [CompleteSpace X] in
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.memLp_backwardTimeAverage (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {h : ℝ} (hh : 0 < h) :
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f) p.q volume := by
  have hr := hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hm := (PParabolic.Analysis.Internal.memLp_movingTimeAverage p hr hh).comp_measurePreserving
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  simpa only [Function.comp_def, ← PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected] using hm

omit [CompleteSpace X] in
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.continuous_backwardTimeAverage (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {h : ℝ} (hh : 0 < h) :
    Continuous (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f) := by
  have hr := hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hc := (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.continuous_movingTimeAverage (hr.locallyIntegrable Fact.out) hh).comp
    (continuous_neg : Continuous (fun t : ℝ => -t))
  simpa only [Function.comp_def, ← PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected] using hc

private theorem tendsto_eLpNorm_backwardTimeAverage_sub {ι : Type*} {l : Filter ι}
    (p : PParabolic.Exponent) {f : ℝ → X} (hf : MemLp f p.q volume)
    {h : ι → ℝ} (hh : ∀ i, 0 < h i) (ht : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (h i) f t-f t)
      p.q volume) l (𝓝 0) := by
  have hr := hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hc := PParabolic.Analysis.Internal.tendsto_eLpNorm_movingTimeAverage_sub p hr hh ht
  have he (i : ι) : eLpNorm (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (h i) f t-f t)
      p.q volume = eLpNorm (fun t => PParabolic.Analysis.Internal.movingTimeAverage (h i) (fun r => f (-r)) t-f (-t))
        p.q volume := by
    have he := eLpNorm_comp_measurePreserving (p := p.q)
      ((PParabolic.Analysis.Internal.memLp_movingTimeAverage p hr (hh i)).sub hr).aestronglyMeasurable
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    change eLpNorm (fun t => PParabolic.Analysis.Internal.movingTimeAverage (h i) (fun r => f (-r)) (-t)-f (-(-t)))
      p.q volume = eLpNorm (fun t => PParabolic.Analysis.Internal.movingTimeAverage (h i) (fun r => f (-r)) t-f (-t))
        p.q volume at he
    simpa only [neg_neg, ← PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected] using he
  simpa only [he, Function.comp_def] using hc

private theorem ae_tendsto_backwardTimeAverage (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) :
    ∀ᵐ t ∂volume, Tendsto (fun h => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (f t)) := by
  have hr := hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hc := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_tendsto_movingTimeAverage_of_memLp p hr)
  filter_upwards [hc] with t ht
  simpa only [Function.comp_def, neg_neg, ← PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected] using ht

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : PParabolic.Exponent) {f : ℝ → X} (hf : MemLp f p.q volume)
    (L : X →L[ℝ] Y) (h t : ℝ) :
    L (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t) = PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun r => L (f r)) t := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected, PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_movingTimeAverage p
    (hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))) L h (-t)

/-- The derivative is the actual backward difference of the original data. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_hasDerivAt_backwardTimeAverage (p : PParabolic.Exponent) {f : ℝ → X}
    (hf : MemLp f p.q volume) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ t ∂volume, HasDerivAt (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f)
      (h⁻¹ • (f t-f (t-h))) t := by
  have hr := hf.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have ha := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_hasDerivAt_movingTimeAverage (hr.locallyIntegrable Fact.out) hh)
  filter_upwards [ha] with t ht
  have hc := ht.scomp t (hasDerivAt_neg t)
  have he : (fun s => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (-r)) (-s)) =
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f := funext fun s => (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected h f s).symm
  change HasDerivAt (fun s => PParabolic.Analysis.Internal.movingTimeAverage h (fun r => f (-r)) (-s))
    ((-1 : ℝ) • h⁻¹ • (f (-(-t+h))-f (-(-t)))) t at hc
  rw [he] at hc
  have heval : -(-t+h) = t-h := by ring
  simpa only [heval, neg_neg, neg_one_smul, ← smul_neg, neg_sub] using hc


/-- Continuous functions of two original Bochner profiles inherit one common
almost-everywhere backward terminal limit. -/
private theorem ae_tendsto_backward_pair_comp
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [TopologicalSpace Z] (p : PParabolic.Exponent)
    {a : ℝ → X} {v : ℝ → Y} (ha : MemLp a p.q volume) (hv : MemLp v p.q volume)
    (F : X × Y → Z) (hF : Continuous F) :
    ∀ᵐ t ∂volume, Tendsto
      (fun h => F (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h a t,PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h v t))
      (𝓝[>] (0 : ℝ)) (𝓝 (F (a t,v t))) := by
  filter_upwards [ae_tendsto_backwardTimeAverage p ha,
    ae_tendsto_backwardTimeAverage p hv] with t hat hvt
  exact (hF.tendsto (a t,v t)).comp (hat.prodMk_nhds hvt)


/-- The backward average of a nonnegative spatial Lp profile is nonnegative. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (p : PParabolic.Exponent) {f : ℝ → Lp ℝ p.q μ}
    (hf0 : ∀ᵐ r ∂volume, ∀ᵐ x ∂μ, 0 ≤ f r x)
    {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∀ᵐ x ∂μ, 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t x := by
  let : IsOrderedModule ℝ (Lp ℝ p.q μ) :=
    { smul_le_smul_of_nonneg_left := by
        intro c hc u v huv
        apply (Lp.coeFn_le (c • u) (c • v)).mp
        filter_upwards [Lp.coeFn_smul c u,Lp.coeFn_smul c v,
          (Lp.coeFn_le u v).mpr huv] with x hx hy hxy
        rw [hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hxy hc
      smul_le_smul_of_nonneg_right := by
        intro u hu c d hcd
        apply (Lp.coeFn_le (c • u) (d • u)).mp
        filter_upwards [Lp.coeFn_smul c u,Lp.coeFn_smul d u,
          (Lp.coeFn_nonneg u).mpr hu] with x hx hy hxy
        rw [hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcd hxy }
  have ho : ∀ᵐ r ∂volume, 0 ≤ f r :=
    hf0.mono fun r hr => (Lp.coeFn_nonneg (f r)).mp hr
  have hs := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae ho
  have hi : 0 ≤ ∫ s in Ioc 0 h, f (t-s) :=
    integral_nonneg_of_ae (ae_restrict_of_ae hs)
  filter_upwards [Lp.coeFn_smul h⁻¹ (∫ s in Ioc 0 h, f (t-s)),
    (Lp.coeFn_nonneg _).mpr hi] with x hx hix
  change (h⁻¹ • ∫ s in Ioc 0 h, f (t-s)) x ≥ 0
  rw [hx]
  exact mul_nonneg (inv_nonneg.mpr hh.le) hix

/-- Averaging the full Sobolev class preserves the nonnegative source range. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.sobolev_backwardTimeAverage_nonneg {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {z : ℝ → PParabolic.Sobolev p ho}
    (hz : MemLp z p.q volume)
    (hz0 : ∀ᵐ r ∂volume, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (z r).val.fst x)
    {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h z t).val.fst x := by
  let L : PParabolic.Sobolev p ho →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (WithLp.fstL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.Internal.sobolevGraph p ho).subtypeL
  have hr := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_nonneg p (f := fun r => L (z r)) hz0 hh t
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_backwardTimeAverage p hz L h t
  rw [← he] at hr
  exact hr

/-- The original full energy data produce backward Sobolev/flux averages,
with their original exponents and simultaneous terminal limits. -/
private theorem exists_backward_energy_flux_profiles
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ι : Type*} {l : Filter ι} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hst : Tendsto s l (𝓝 0)) :
    ∃ (z : ℝ → PParabolic.Sobolev p hD)
      (F : ℝ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)),
      MemLp z p.q volume ∧ MemLp F p.dual.q volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => V (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t)) ∧
        (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => PParabolic.Equation.pFlux p (G (x,t)))) ∧
      (∀ t ∉ Ioo b T, z t = 0 ∧ F t = 0) ∧
      Tendsto (fun i => eLpNorm (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s i) z t-z t)
        p.q volume) l (𝓝 0) ∧
      Tendsto (fun i => eLpNorm (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage (s i) F t-F t)
        p.dual.q volume) l (𝓝 0) ∧
      (∀ᵐ t ∂volume,
        Tendsto (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage r z t) (𝓝[>] (0 : ℝ)) (𝓝 (z t)) ∧
        Tendsto (fun r => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage r F t) (𝓝[>] (0 : ℝ)) (𝓝 (F t))) := by
  obtain ⟨z,F,hz,hF,hsec,hzero⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_zeroExtended_energy_flux_profiles hD hb hE
  exact ⟨z,F,hz,hF,hsec,hzero,tendsto_eLpNorm_backwardTimeAverage_sub p hz hs hst,
    tendsto_eLpNorm_backwardTimeAverage_sub p.dual hF hs hst,
    (ae_tendsto_backwardTimeAverage p hz).and (ae_tendsto_backwardTimeAverage p.dual hF)⟩


/-- Original nonnegative full-energy majorants have nonnegative backward
Sobolev averages on every window, including windows meeting the zero extension. -/
private theorem exists_nonnegative_backward_majorant_profile
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    (h0 : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V z) :
    ∃ z : ℝ → PParabolic.Sobolev p hD, MemLp z p.q volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => V (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t))) ∧
      (∀ t ∉ Ioo b T, z t = 0) ∧
      (∀ h : ℝ, 0 < h → ∀ t : ℝ,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h z t).val.fst x) ∧
      (∀ᵐ t ∂volume, Tendsto (fun h => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h z t)
        (𝓝[>] (0 : ℝ)) (𝓝 (z t))) := by
  obtain ⟨z,F,hz,_hF,hsec,hzero⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_zeroExtended_energy_flux_profiles hD hb hE
  have hslab : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (z t).val.fst x := by
    filter_upwards [hsec,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections h0] with t ht hrt
    filter_upwards [ht.1,hrt] with x hx hVx
    rw [hx]
    exact hVx
  have hall : ∀ᵐ t ∂volume, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (z t).val.fst x := by
    have hsl := (ae_restrict_iff' measurableSet_Ioo).mp hslab
    filter_upwards [hsl] with t ht
    by_cases hm : t ∈ Ioo b T
    · exact ht hm
    · rw [(hzero t hm).1]
      filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      change 0 ≤ (0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x
      rw [hx]
      exact le_refl _
  exact ⟨z,hz,hsec.mono (fun _ ht => ⟨ht.1,ht.2.1⟩),
    fun t ht => (hzero t ht).1,
    fun h hh t => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.sobolev_backwardTimeAverage_nonneg hz hall hh t,
    ae_tendsto_backwardTimeAverage p hz⟩


omit [CompleteSpace X] in
/-- Small original H norms on the bottom half-line control the actual
backward means there, including all windows meeting the zero extension. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.norm_backwardTimeAverage_le_on_bottom
    (p : PParabolic.Exponent) {f : ℝ → X} (hf : MemLp f p.q volume)
    {c ε h t : ℝ} (hh : 0 < h) (ht : t < c)
    (hsmall : ∀ᵐ r ∂volume, r < c → ‖f r‖ ≤ ε) :
    ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t‖ ≤ ε := by
  have hs := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae hsmall
  have hi := Wiener.LocalEnergy.Weak.Testing.integrableOn_backwardTimeAverage p hf h t
  have hI : (∫ s in Ioc 0 h, ‖f (t-s)‖) ≤ ∫ _s in Ioc 0 h, ε := by
    apply integral_mono_ae hi.norm (integrable_const ε)
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem measurableSet_Ioc] with s hs' hsw
    exact hs' ((sub_lt_self t hsw.1).trans ht)
  calc
    ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h f t‖ = h⁻¹*‖∫ s in Ioc 0 h, f (t-s)‖ := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
    _ ≤ h⁻¹*(∫ s in Ioc 0 h, ‖f (t-s)‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hh.le)
    _ ≤ h⁻¹*(∫ _s in Ioc 0 h, ε) := mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hh.le)
    _ = ε := by
      simp only [integral_const,measureReal_def,Measure.restrict_apply_univ,
        Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hh.le,smul_eq_mul]
      rw [← mul_assoc,inv_mul_cancel₀ hh.ne',one_mul]

end Wiener.LocalEnergy.Weak.Testing
