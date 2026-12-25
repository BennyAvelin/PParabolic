/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Evolution.PositivePartDifferenceIntegrability
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff
namespace Wiener.Evolution

theorem _root_.PParabolic.Equation.Internal.Evolution.memLp_flux_profile_source {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (b T : ℝ) (a : PParabolic.FunctionSpaces.Evolution.Time b T → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    MemLp (fun t => PParabolic.Equation.Internal.pFluxLp p (a t)) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨e, _, hsec⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := PParabolic.HilbertVec n) p.q p.q_lt_top.ne
  let U := e.symm (ha.toLp a)
  have hU : MemLp (fun y => U y) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := Lp.memLp U
  have husec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (a t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => U (x,t) := by
    filter_upwards [hsec (ha.toLp a), ha.coeFn_toLp] with t ht ha'
    rw [ha'] at ht
    exact ht
  have hPU : MemLp (fun y => PParabolic.Equation.pFlux p (U y)) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.Equation.Internal.memLp_pFlux p hU
  let P := hPU.toLp (fun y => PParabolic.Equation.pFlux p (U y))
  obtain ⟨e', he', _⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := PParabolic.HilbertVec n) p.dual.q p.dual.q_lt_top.ne
  let V := e' P
  have hmeas : MeasurableSet {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T | P y = PParabolic.Equation.pFlux p (U y)} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable P).measurable
      ((PParabolic.Equation.Internal.continuous_pFlux p).comp_stronglyMeasurable (Lp.stronglyMeasurable U)).measurable
  have hpae : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, P (x,t) = PParabolic.Equation.pFlux p (U (x,t)) :=
    (Measure.ae_ae_comm hmeas).mp ((Measure.ae_prod_iff_ae_ae hmeas).mp hPU.coeFn_toLp)
  have heq : (fun t => PParabolic.Equation.Internal.pFluxLp p (a t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (V : PParabolic.FunctionSpaces.Evolution.Time b T → _) := by
    filter_upwards [husec, he' P, hpae] with t hu ht hp
    apply Lp.ext
    exact (PParabolic.Equation.Internal.coeFn_pFluxLp p (a t)).trans
      ((hu.fun_comp (PParabolic.Equation.pFlux p)).trans (ht.trans hp).symm)
  exact (Lp.memLp V).ae_eq heq.symm

theorem _root_.PParabolic.Equation.Internal.Evolution.source_difference_test_pairings_integrable {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hut : MemLp ut p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvt : MemLp vt p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable (fun t => (ut t-vt t) (ψ t) +
      PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (ho := ho) (hb := hb)
        (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t => F t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hgu : MemLp (fun t => (u t).val.snd) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hu.of_le (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (ae_of_all _ fun t => WithLp.norm_snd_le _ (u t).val)
  have hgv : MemLp (fun t => (v t).val.snd) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hv.of_le (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_of_all _ fun t => WithLp.norm_snd_le _ (v t).val)
  have hflux := (PParabolic.Equation.Internal.Evolution.memLp_flux_profile_source p D b T _ hgu).sub (PParabolic.Equation.Internal.Evolution.memLp_flux_profile_source p D b T _ hgv)
  have hK := (PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)).comp_memLp' hflux
  let _ := p.holder_conjugate
  have htime := memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 (hut.sub hvt) hψ)
  have hspace := memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hK hψ)
  have hforce := memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hF hψ)
  exact ⟨htime.add hspace, hforce⟩

private theorem exists_simpleFunc_approx_in_set_source {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (f : α → E) (hf : MemLp f q μ) (S : Set E) (h0 : (0 : E) ∈ S)
    (hS : ∀ᵐ t ∂μ, f t ∈ S) :
    ∃ fns : ℕ → SimpleFunc α E, (∀ j t, fns j t ∈ S) ∧ (∀ j, MemLp (fns j) q μ) ∧
      Tendsto (fun j => eLpNorm (fun t => fns j t-f t) q μ) atTop (𝓝 0) := by
  borelize E
  let f0 := hf.aestronglyMeasurable.mk f
  have hf0 : MemLp f0 q μ := hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
  let S0 := (range f0 ∩ S) ∪ {0}
  have h00 : (0 : E) ∈ S0 := Or.inr (mem_singleton 0)
  have hsub : S0 ⊆ range f0 ∪ {0} := by
    rintro x (hx | hx)
    · exact Or.inl hx.1
    · exact Or.inr hx
  have hsep := ((hf.aestronglyMeasurable.stronglyMeasurable_mk.isSeparable_range).union (finite_singleton (0:E)).isSeparable).mono hsub
  let _ : TopologicalSpace.SeparableSpace S0 := hsep.separableSpace
  let fns := SimpleFunc.approxOn f0 hf.aestronglyMeasurable.measurable_mk S0 0 h00
  have hs0 : ∀ᵐ t ∂μ, f0 t ∈ closure S0 := by
    filter_upwards [hS, hf.aestronglyMeasurable.ae_eq_mk] with t ht he
    apply subset_closure
    refine Or.inl ⟨mem_range_self t, ?_⟩
    change hf.aestronglyMeasurable.mk f t ∈ S
    rw [← he]
    exact ht
  refine ⟨fns, ?_, ?_, ?_⟩
  · intro j t
    have hh := SimpleFunc.approxOn_mem hf.aestronglyMeasurable.measurable_mk h00 j t
    rcases hh with hx | hx
    · exact hx.2
    · exact (mem_singleton_iff.mp hx) ▸ h0
  · intro j
    exact SimpleFunc.memLp_approxOn hf.aestronglyMeasurable.measurable_mk hf0 h00 MemLp.zero j
  · have ht := SimpleFunc.tendsto_approxOn_Lp_eLpNorm hf.aestronglyMeasurable.measurable_mk h00 hq hs0
      (by simpa only [sub_zero] using hf0.eLpNorm_lt_top)
    convert ht using 1
    funext j
    apply eLpNorm_congr_ae
    exact hf.aestronglyMeasurable.ae_eq_mk.mono fun t ht => congrArg (fun x => fns j t-x) ht

private theorem exists_supported_simpleFunc_approx_in_set_source {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (f : α → E) (hf : MemLp f q μ) (S : Set E) (h0 : (0 : E) ∈ S)
    (hS : ∀ᵐ t ∂μ, f t ∈ S) (A : Set α) (hA : MeasurableSet A)
    (hfzero : ∀ᵐ t ∂μ, t ∉ A → f t = 0) :
    ∃ fns : ℕ → SimpleFunc α E, (∀ j t, fns j t ∈ S) ∧
      (∀ j t, t ∉ A → fns j t = 0) ∧ (∀ j, MemLp (fns j) q μ) ∧
      Tendsto (fun j => eLpNorm (fun t => fns j t-f t) q μ) atTop (𝓝 0) := by
  obtain ⟨fn, hfn, hmem, hlim⟩ := exists_simpleFunc_approx_in_set_source hq f hf S h0 hS
  let fns := fun j => (fn j).restrict A
  have heq (j : ℕ) : (fns j : α → E) = A.indicator (fn j) := SimpleFunc.coe_restrict _ hA
  refine ⟨fns, ?_, ?_, ?_, ?_⟩
  · intro j t
    rw [heq]
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht]
      exact hfn j t
    · rw [indicator_of_notMem ht]
      exact h0
  · intro j t ht
    rw [heq, indicator_of_notMem ht]
  · intro j
    rw [heq]
    exact (hmem j).indicator hA.nullMeasurableSet
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => (show (0 : ℝ≥0∞) ≤ _ from bot_le))
    apply Eventually.of_forall
    intro j
    have hd : (fun t => fns j t-f t) =ᵐ[μ] A.indicator (fun t => fn j t-f t) := by
      filter_upwards [hfzero] with t ht
      rw [heq]
      by_cases hta : t ∈ A
      · rw [indicator_of_mem hta, indicator_of_mem hta]
      · rw [indicator_of_notMem hta, indicator_of_notMem hta, ht hta, sub_self]
    rw [eLpNorm_congr_ae hd]
    exact eLpNorm_indicator_le _ hA.nullMeasurableSet

private theorem exists_nonneg_dirichlet_smooth_approx_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) :
    ∃ zs : ℕ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ k, ∃ φ : PParabolic.Space n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ D ∧ (∀ x, 0 ≤ φ x) ∧
        (zs k).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ) ∧ Tendsto zs atTop (𝓝 z) := by
  obtain ⟨ws, hw, hlim⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_smoothClasses_tendsto p ho z.toClass hz
  have hzero (k : ℕ) : (ws k).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p ho := by
    obtain ⟨φ, hφ, hc, hs, _, heq⟩ := hw k
    rw [heq]
    exact PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph p ho φ hφ hc hs
  let zs := fun k => PParabolic.FunctionSpaces.DirichletSpace.fromClass (hn := hn) (hb := hb) ⟨(ws k).val, hzero k⟩
  refine ⟨zs, ?_, ?_⟩
  · intro k
    obtain ⟨φ, hφ, hc, hs, hnonneg, heq⟩ := hw k
    refine ⟨φ, hφ, hc, hs, hnonneg, ?_⟩
    change (ws k).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ
    rw [heq]
    exact ((hφ.continuous.memLp_of_hasCompactSupport hc).restrict D).coeFn_toLp
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := tendsto_iff_norm_sub_tendsto_zero.mp hlim
    apply squeeze_zero (fun k => norm_nonneg (zs k-z)) _ ht
    intro k
    rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]
    exact WithLp.norm_snd_le _ ((ws k-PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho z.toClass).val)

private theorem exists_nonneg_temporally_supported_simple_approx_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (ψ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x)
    (htemp : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ∉ Icc a c → ψ t = 0) :
    ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∃ fns : ℕ → SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
        (∀ j t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (fns j t).scalarLp x) ∧
        (∀ j t, t.val ∉ Icc a c → fns j t = 0) ∧
        (∀ j, MemLp (fns j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
        Tendsto (fun j => eLpNorm (fun t => fns j t-ψ t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  obtain ⟨a,c,hba,hac,hcT,hzero⟩ := htemp
  let S := {z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb | ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x}
  have h0 : (0 : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) ∈ S := by
    change ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (0 : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb).scalarLp x
    rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero]
    filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    rw [hx]
    exact le_rfl
  let A := {t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Icc a c}
  have hA : MeasurableSet A := measurableSet_Icc.preimage measurable_subtype_coe
  obtain ⟨fns,hpos,hsupp,hm,hlim⟩ := exists_supported_simpleFunc_approx_in_set_source
    p.q_lt_top.ne ψ hψ S h0 hnonneg A hA hzero
  exact ⟨a,c,hba,hac,hcT,fns,hpos,hsupp,hm,hlim⟩

private theorem holder_triple_double_source (p : PParabolic.Exponent) :
    ENNReal.HolderTriple (p.q*2) (p.q*2) p.q := by
  constructor
  rw [ENNReal.mul_inv (Or.inl p.q_ne_zero) (Or.inl p.q_lt_top.ne), ← mul_add,
    ENNReal.HolderConjugate.inv_add_inv_eq_one (2:ℝ≥0∞) (2:ℝ≥0∞), mul_one]

private theorem tendsto_square_indicator_source {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : PParabolic.Exponent) (f : α → ℝ) (hf : MemLp f (p.q*2) μ)
    (hf01 : ∀ x, f x = 0 ∨ f x = 1)
    (g : ℕ → α → ℝ) (hg : ∀ j, MemLp (g j) (p.q*2) μ)
    (hconv : Tendsto (fun j => eLpNorm (fun x => g j x-f x) (p.q*2) μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun x => (g j x)^2-f x) p.q μ) atTop (𝓝 0) := by
  let _ := holder_triple_double_source p
  have hq : 1 ≤ p.q*2 := p.q_one_lt.le.trans (by
    exact le_mul_of_one_le_right (show (0:ℝ≥0∞) ≤ p.q from bot_le) (by norm_num))
  let N := eLpNorm f (p.q*2) μ
  have hN : N ≠ ⊤ := hf.eLpNorm_ne_top
  have hsum (j : ℕ) : eLpNorm (fun x => g j x+f x) (p.q*2) μ ≤
      eLpNorm (fun x => g j x-f x) (p.q*2) μ + (N+N) := by
    have heq : (fun x => g j x+f x) = (fun x => g j x-f x) + (f+f) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact (eLpNorm_add_le hq).trans
      (add_le_add le_rfl (eLpNorm_add_le hq))
  have hbound (j : ℕ) : eLpNorm (fun x => (g j x)^2-f x) p.q μ ≤
      eLpNorm (fun x => g j x-f x) (p.q*2) μ *
        (eLpNorm (fun x => g j x-f x) (p.q*2) μ + (N+N)) := by
    have heq : (fun x => (g j x)^2-f x) = (fun x => (g j x-f x)*(g j x+f x)) := by
      funext x
      rcases hf01 x with hx|hx <;> rw [hx] <;> ring
    rw [heq]
    have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (p := p.q*2) (q := p.q*2) (r := p.q)
      (f := fun x => g j x-f x) (g := fun x => g j x+f x)
      (fun x y : ℝ => x*y) 1 (by fun_prop)
      ((hg j).aestronglyMeasurable.sub hf.aestronglyMeasurable)
      ((hg j).aestronglyMeasurable.add hf.aestronglyMeasurable)
      (ae_of_all μ fun x => by simp only [NNReal.coe_one, one_mul, norm_mul]; exact le_rfl)
    have hh' : eLpNorm (fun x => (g j x-f x)*(g j x+f x)) p.q μ ≤
        eLpNorm (fun x => g j x-f x) (p.q*2) μ * eLpNorm (fun x => g j x+f x) (p.q*2) μ := by
      simpa only [ENNReal.coe_one, one_mul] using hh
    exact hh'.trans
      (mul_le_mul_of_nonneg_left (hsum j) (show (0:ℝ≥0∞) ≤ _ from bot_le))
  have ht : Tendsto (fun j => eLpNorm (fun x => g j x-f x) (p.q*2) μ *
      (eLpNorm (fun x => g j x-f x) (p.q*2) μ + (N+N))) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.mul hconv
      (Or.inr (by simpa only [zero_add] using ENNReal.add_ne_top.mpr ⟨hN,hN⟩))
      (hconv.add_const (N+N)) (Or.inr ENNReal.zero_ne_top)
    simpa only [zero_add, zero_mul] using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => (show (0:ℝ≥0∞) ≤ _ from bot_le)) (Eventually.of_forall hbound)

private theorem exists_nonneg_time_indicator_approx_source (p : PParabolic.Exponent)
    (b T a c : ℝ) (hba : b < a) (hcT : c < T)
    (E : Set ℝ) (hE : MeasurableSet E) (hEK : E ⊆ Icc a c) :
    ∃ θ : ℕ → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (θ j) ∧ HasCompactSupport (θ j) ∧
        tsupport (θ j) ⊆ Ioo b T ∧ (∀ t, 0 ≤ θ j t)) ∧
      (∀ j, MemLp (θ j) p.q volume) ∧
      Tendsto (fun j => eLpNorm (fun t => θ j t-E.indicator (fun _ => (1:ℝ)) t)
        p.q volume) atTop (𝓝 0) := by
  let f := E.indicator (fun _ => (1:ℝ))
  have hEfin : volume E ≠ ⊤ := ne_of_lt ((measure_mono hEK).trans_lt (measure_Icc_lt_top : volume (Icc a c) < ⊤))
  have hf : MemLp f (p.q*2) volume := memLp_indicator_const _ hE.nullMeasurableSet 1 (Or.inr hEfin)
  have hqtop : p.q*2 ≠ ⊤ := ENNReal.mul_ne_top p.q_lt_top.ne (by norm_num)
  have hq : 1 ≤ p.q*2 := p.q_one_lt.le.trans (by
    exact le_mul_of_one_le_right (show (0:ℝ≥0∞) ≤ p.q from bot_le) (by norm_num))
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have happrox (j : ℕ) := hf.exist_eLpNorm_sub_le hqtop hq (hε j)
  choose g hgc hgd hgerr using happrox
  have hg (j : ℕ) : MemLp (g j) (p.q*2) volume := (hgd j).continuous.memLp_of_hasCompactSupport (hgc j)
  have hconv : Tendsto (fun j => eLpNorm (fun t => g j t-f t) (p.q*2) volume) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => ENNReal.ofReal (ε j)) atTop (𝓝 0) := by
      simpa only [ε, Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => (show (0:ℝ≥0∞) ≤ _ from bot_le))
    exact Eventually.of_forall fun j => by
      rw [show (fun t => g j t-f t) = g j-f from rfl, eLpNorm_sub_comm]
      exact hgerr j
  have hf01 (t : ℝ) : f t = 0 ∨ f t = 1 := by
    by_cases ht : t ∈ E
    · exact Or.inr (indicator_of_mem ht _)
    · exact Or.inl (indicator_of_notMem ht _)
  have hsq := tendsto_square_indicator_source p f hf hf01 g hg hconv
  have hKU : Icc a c ⊆ Ioo b T := fun _ ht => ⟨hba.trans_le ht.1, ht.2.trans_lt hcT⟩
  obtain ⟨χ,hχd,hχc,hχs,hχ01,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff isCompact_Icc isOpen_Ioo hKU
  have hχf (t : ℝ) : χ t*f t = f t := by
    by_cases ht : t ∈ E
    · have hc : χ t = 1 := hχ1.self_of_nhdsSet t (hEK ht)
      rw [hc, one_mul]
    · rw [show f t = 0 from indicator_of_notMem ht _, mul_zero]
  let θ := fun j t => χ t*(g j t)^2
  refine ⟨θ, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hχd.mul ((hgd j).pow 2), hχc.mul_right, tsupport_mul_subset_left.trans hχs,
      fun t => mul_nonneg (hχ01 t).1 (sq_nonneg _)⟩
  · intro j
    exact (hχd.mul ((hgd j).pow 2)).continuous.memLp_of_hasCompactSupport hχc.mul_right
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
      (Eventually.of_forall fun _ => (show (0:ℝ≥0∞) ≤ _ from bot_le))
    apply Eventually.of_forall
    intro j
    apply eLpNorm_mono_ae (((hχd.continuous.mul ((hgd j).continuous.pow 2)).aestronglyMeasurable).sub
      hf.aestronglyMeasurable)
    exact ae_of_all volume fun t => by
      have he : θ j t-f t = χ t*((g j t)^2-f t) := by dsimp [θ]; rw [mul_sub, hχf]
      change ‖θ j t - f t‖ ≤ _
      rw [he, norm_mul, Real.norm_of_nonneg (hχ01 t).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 t).2

private theorem eLpNorm_time_restriction_le_source {E : Type*} [NormedAddCommGroup E]
    (b T : ℝ) (f : ℝ → E) (q : ℝ≥0∞) :
    eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ eLpNorm f q volume := by
  have he : eLpNorm f q (volume.restrict (Ioo b T)) =
      eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    rw [← map_comap_subtype_coe measurableSet_Ioo,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioo).eLpNorm_map_measure]
    rfl
  rw [← he]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

private theorem memLp_time_restriction_source {E : Type*} [NormedAddCommGroup E]
    (b T : ℝ) {f : ℝ → E} {q : ℝ≥0∞} (hf : MemLp f q volume) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have h := hf.mono_measure (Measure.restrict_le_self (s := Ioo b T))
  rw [← map_comap_subtype_coe measurableSet_Ioo,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).memLp_map_measure_iff] at h
  exact h

private theorem exists_subtype_time_indicator_approx_source (p : PParabolic.Exponent)
    (b T a c : ℝ) (hba : b < a) (hcT : c < T)
    (E : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hE : MeasurableSet E)
    (hEK : E ⊆ {t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Icc a c}) :
    ∃ θ : ℕ → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (θ j) ∧ HasCompactSupport (θ j) ∧
        tsupport (θ j) ⊆ Ioo b T ∧ (∀ t, 0 ≤ θ j t)) ∧
      (∀ j, MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => θ j t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      Tendsto (fun j => eLpNorm (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => θ j t.val-E.indicator (fun _ => (1:ℝ)) t)
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let E' := (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) '' E
  have hE' : MeasurableSet E' := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image' hE
  have hEK' : E' ⊆ Icc a c := by
    rintro _ ⟨t,ht,rfl⟩
    exact hEK ht
  obtain ⟨θ,hθ,hm,hlim⟩ := exists_nonneg_time_indicator_approx_source p b T a c hba hcT E' hE' hEK'
  refine ⟨θ,hθ,fun j => memLp_time_restriction_source b T (hm j),?_⟩
  have heq (t : PParabolic.FunctionSpaces.Evolution.Time b T) : E'.indicator (fun _ => (1:ℝ)) t.val = E.indicator (fun _ => (1:ℝ)) t := by
    have hmem : t.val ∈ E' ↔ t ∈ E := by
      constructor
      · rintro ⟨s,hs,heq⟩
        exact (Subtype.val_injective heq) ▸ hs
      · exact fun ht => ⟨t,ht,rfl⟩
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht, indicator_of_mem (hmem.mpr ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mp ht)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => (show (0:ℝ≥0∞) ≤ _ from bot_le))
  apply Eventually.of_forall
  intro j
  have hh := eLpNorm_time_restriction_le_source b T (fun t => θ j t-E'.indicator (fun _ => (1:ℝ)) t) p.q
  simpa only [heq] using hh

theorem _root_.PParabolic.Equation.Internal.Evolution.memLp_const_smul_source {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {μ : Measure α} {q : ℝ≥0∞}
    (f : α → ℝ) (hf : MemLp f q μ) (z : X) : MemLp (fun t => f t • z) q μ := by
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
    (ContinuousLinearMap.toSpanSingleton ℝ z).comp_memLp' hf

private theorem toLp_const_smul_source {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : α → ℝ) (hf : MemLp f q μ) (z : X) (hz : MemLp (fun t => f t • z) q μ) :
    hz.toLp (fun t => f t • z) =
      (ContinuousLinearMap.toSpanSingleton ℝ z).compLpL q μ (hf.toLp f) := by
  let A := ContinuousLinearMap.toSpanSingleton ℝ z
  apply Lp.ext
  filter_upwards [hz.coeFn_toLp, A.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp] with t ht hA hf'
  rw [ht, hA, hf']
  rfl

theorem _root_.PParabolic.Equation.Internal.Evolution.nonpos_indicator_of_nonpos_smooth_time_source {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (p : PParabolic.Exponent)
    (b T a c : ℝ) (hba : b < a) (hcT : c < T)
    (E : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hE : MeasurableSet E)
    (hEK : E ⊆ {t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Icc a c})
    (L : Lp X p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ) (z : X)
    (htest : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo b T → (∀ t, 0 ≤ θ t) →
      ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => θ t.val • z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        L (hm.toLp (fun t => θ t.val • z)) ≤ 0) :
    L (indicatorConstLp p.q hE (measure_ne_top _ _) z) ≤ 0 := by
  obtain ⟨θ,hθ,hmem,hlim⟩ := Wiener.Evolution.exists_subtype_time_indicator_approx_source p b T a c hba hcT E hE hEK
  let f := E.indicator (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => (1:ℝ))
  have hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := memLp_indicator_const _ hE.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))
  let A := ContinuousLinearMap.toSpanSingleton ℝ z
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) => θ j t.val)
    hmem f hf).mpr hlim
  have hAlim := ((A.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).continuous.tendsto (hf.toLp f)).comp ht
  have hineq : L (A.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (hf.toLp f)) ≤ 0 := by
    apply le_of_tendsto (L.continuous.tendsto _ |>.comp hAlim)
    exact Eventually.of_forall fun j => by
      have hj := htest (θ j) (hθ j).1 (hθ j).2.1 (hθ j).2.2.1 (hθ j).2.2.2
        (PParabolic.Equation.Internal.Evolution.memLp_const_smul_source _ (hmem j) z)
      rw [Wiener.Evolution.toLp_const_smul_source _ (hmem j) z] at hj
      exact hj
  have heq : A.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (hf.toLp f) =
      indicatorConstLp p.q hE (measure_ne_top _ _) z := by
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp,
      indicatorConstLp_coeFn (p := p.q) (hs := hE) (hμs := measure_ne_top _ _) (c := z)] with t hA ht hz
    rw [hA, ht, hz]
    change E.indicator (fun _ => (1:ℝ)) t • z = E.indicator (fun _ => z) t
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht, indicator_of_mem ht, one_smul]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_smul]
  rwa [heq] at hineq

private theorem tendsto_indicatorConstLp_value_source {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} (p : PParabolic.Exponent) {E : Set α}
    (hE : MeasurableSet E) (hEf : μ E ≠ ⊤) (z : ℕ → X) (w : X)
    (hzw : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun j => indicatorConstLp p.q hE hEf (z j)) atTop
      (𝓝 (indicatorConstLp p.q hE hEf w)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (j : ℕ) : ‖indicatorConstLp p.q hE hEf (z j)-indicatorConstLp p.q hE hEf w‖ =
      ‖z j-w‖*μ.real E^(1/p.q.toReal) := by
    rw [indicatorConstLp_sub, norm_indicatorConstLp p.q_ne_zero p.q_lt_top.ne]
  simpa only [he, zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hzw).mul_const (μ.real E^(1/p.q.toReal))

private theorem nonpos_indicator_of_nonpos_smooth_tensors_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T a c : ℝ) (hba : b < a) (hcT : c < T)
    (E : Set (PParabolic.FunctionSpaces.Evolution.Time b T)) (hE : MeasurableSet E)
    (hEK : E ⊆ {t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Icc a c})
    (L : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ)
    (htest : ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      (z.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo b T →
      (∀ t, 0 ≤ θ t) →
      ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => θ t.val • z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        L (hm.toLp (fun t => θ t.val • z)) ≤ 0)
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) :
    L (indicatorConstLp p.q hE (measure_ne_top _ _) z) ≤ 0 := by
  obtain ⟨zs,hzs,hlim⟩ := exists_nonneg_dirichlet_smooth_approx_source hn p ho hb z hz
  have ht := tendsto_indicatorConstLp_value_source (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p hE (measure_ne_top _ _) zs z hlim
  apply le_of_tendsto (L.continuous.tendsto _ |>.comp ht)
  apply Eventually.of_forall
  intro j
  obtain ⟨φ,hφ,hc,hs,h0,hval⟩ := hzs j
  exact PParabolic.Equation.Internal.Evolution.nonpos_indicator_of_nonpos_smooth_time_source p b T a c hba hcT E hE hEK L (zs j)
    (htest (zs j) φ hφ hc hs h0 hval)

private theorem lp_finset_sum_coeFn_source {α X ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (s : Finset ι) (f : ι → Lp X q μ) :
    (∑ i ∈ s, f i : Lp X q μ) =ᵐ[μ] (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero X q μ] with t ht
      exact ht
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with t ht hs
      simp only [Pi.add_apply] at ht
      rw [ht, hs, Finset.sum_insert hi]

theorem _root_.PParabolic.Equation.Internal.Evolution.nonpos_simpleFunc_of_nonpos_indicators_source {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) (L : Lp X p.q μ →L[ℝ] ℝ) (f : SimpleFunc α X) (hf : MemLp f p.q μ)
    (hterm : ∀ z ∈ f.range,
      L (indicatorConstLp p.q (f.measurableSet_fiber z) (measure_ne_top _ _) z) ≤ 0) :
    L (hf.toLp f) ≤ 0 := by
  classical
  let I := fun z => indicatorConstLp p.q (f.measurableSet_fiber z) (measure_ne_top μ _) z
  have heq : hf.toLp f = ∑ z ∈ f.range, I z := by
    apply Lp.ext
    have hall : ∀ᵐ t ∂μ, ∀ z ∈ f.range, I z t = (f ⁻¹' {z}).indicator (fun _ => z) t := by
      apply (Filter.eventually_all_finset f.range).mpr
      intro z _
      exact indicatorConstLp_coeFn
    filter_upwards [hf.coeFn_toLp, Wiener.Evolution.lp_finset_sum_coeFn_source f.range I, hall] with t ht hsum hI
    rw [ht, hsum]
    rw [Finset.sum_congr rfl (fun z hz => hI z hz)]
    have hs := Finset.sum_eq_single (s := f.range)
      (f := fun z => (f ⁻¹' {z}).indicator (fun _ => z) t) (f t)
      (by
        intro z _ hz
        apply indicator_of_notMem
        exact fun he => hz he.symm)
      (fun h => (h (SimpleFunc.mem_range_self f t)).elim)
    rw [hs, indicator_of_mem (show t ∈ f ⁻¹' {f t} from rfl)]
  rw [heq, map_sum]
  exact Finset.sum_nonpos hterm

theorem _root_.PParabolic.Equation.Internal.Evolution.indicatorConstLp_zero_source {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] {μ : Measure α} (p : PParabolic.Exponent) {E : Set α}
    (hE : MeasurableSet E) (hEf : μ E ≠ ⊤) :
    indicatorConstLp p.q hE hEf (0 : X) = 0 := by
  apply norm_eq_zero.mp
  rw [norm_indicatorConstLp p.q_ne_zero p.q_lt_top.ne, norm_zero, zero_mul]

theorem _root_.PParabolic.Equation.Internal.Evolution.nonpos_of_nonpos_smooth_tensors_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (L : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ)
    (htest : ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      (z.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo b T →
      (∀ t, 0 ≤ θ t) →
      ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => θ t.val • z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        L (hm.toLp (fun t => θ t.val • z)) ≤ 0)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x)
    (htemp : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ∉ Icc a c → ψ t = 0) :
    L (hψ.toLp ψ) ≤ 0 := by
  obtain ⟨a,c,hba,_hac,hcT,fns,hpos,hzero,hm,hlim⟩ :=
    Wiener.Evolution.exists_nonneg_temporally_supported_simple_approx_source hn p ho hb b T ψ hψ hnonneg htemp
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun j => (fns j : PParabolic.FunctionSpaces.Evolution.Time b T → _)) hm ψ hψ).mpr hlim
  apply le_of_tendsto (L.continuous.tendsto _ |>.comp ht)
  apply Eventually.of_forall
  intro j
  apply PParabolic.Equation.Internal.Evolution.nonpos_simpleFunc_of_nonpos_indicators_source p L (fns j) (hm j)
  intro z hz
  by_cases hzz : z = 0
  · rw [hzz, PParabolic.Equation.Internal.Evolution.indicatorConstLp_zero_source p, map_zero]
  · have hEK : (fns j ⁻¹' {z}) ⊆ {t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Icc a c} := by
      intro t ht
      by_contra hn
      have hfzero := hzero j t hn
      exact hzz (ht.symm.trans hfzero)
    obtain ⟨t,ht⟩ := SimpleFunc.mem_range.mp hz
    have hzpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x := by
      rw [← ht]
      exact hpos j t
    exact Wiener.Evolution.nonpos_indicator_of_nonpos_smooth_tensors_source hn p ho hb b T a c hba hcT
      (fns j ⁻¹' {z}) ((fns j).measurableSet_fiber z) hEK L htest z hzpos

theorem _root_.PParabolic.Equation.Internal.Evolution.tsupport_mul_tensor_subset_source {n : ℕ} (φ : PParabolic.Space n → ℝ) (θ : ℝ → ℝ) :
    tsupport (fun y : PParabolic.Space n × ℝ => φ y.1*θ y.2) ⊆ tsupport φ ×ˢ tsupport θ := by
  apply closure_minimal _ ((isClosed_tsupport φ).prod (isClosed_tsupport θ))
  intro y hy
  have hne : φ y.1 ≠ 0 ∧ θ y.2 ≠ 0 := mul_ne_zero_iff.mp hy
  exact ⟨subset_tsupport φ hne.1, subset_tsupport θ hne.2⟩

private theorem nonneg_smooth_tensor_test_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D) (hφ0 : ∀ x, 0 ≤ φ x) (hz : z.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo b T) (hθ0 : ∀ t, 0 ≤ θ t) :
    ContDiff ℝ ∞ (fun y : PParabolic.Space n × ℝ => φ y.1*θ y.2) ∧
      HasCompactSupport (fun y : PParabolic.Space n × ℝ => φ y.1*θ y.2) ∧
      tsupport (fun y : PParabolic.Space n × ℝ => φ y.1*θ y.2) ⊆ D ×ˢ Ioo b T ∧
      (∀ y : PParabolic.Space n × ℝ, 0 ≤ φ y.1*θ y.2) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (θ t.val • z).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ x*θ t.val) := by
  have hs := PParabolic.Equation.Internal.Evolution.tsupport_mul_tensor_subset_source φ θ
  refine ⟨(hφ.comp contDiff_fst).mul (hθ.comp contDiff_snd),
    (hcφ.prod hcθ).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Set.prod_mono hsφ hsθ), fun y => mul_nonneg (hφ0 _) (hθ0 _), ?_⟩
  apply Eventually.of_forall
  intro t
  rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul]
  filter_upwards [Lp.coeFn_smul (θ t.val) z.scalarLp, hz] with x hx hz
  rw [hx, Pi.smul_apply, smul_eq_mul, hz, mul_comm]

theorem _root_.PParabolic.Equation.Internal.Evolution.source_positive_difference_test_extension {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (_hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (b T : ℝ) (_hbt : b < T)
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hut : MemLp ut p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvt : MemLp vt p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hineq : ∀ φ : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
      (∀ y, 0 ≤ φ y) →
      ∀ ψ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (ψ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,t.val)) →
        (∫ t, ((ut t - vt t) (ψ t) +
          PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (ho := ho) (hb := hb)
            (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd - PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t))
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ∫ t, F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :
    ∀ ψ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x) →
      (∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ∉ Icc a c → ψ t = 0) →
      Integrable (fun t => (ut t-vt t) (ψ t) +
        PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (ho := ho) (hb := hb)
          (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd - PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      Integrable (fun t => F t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∫ t, ((ut t-vt t) (ψ t) +
        PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (ho := ho) (hb := hb)
          (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd - PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ∫ t, F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let K := PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
  have hgu : MemLp (fun t => (u t).val.snd) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hu.of_le (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (ae_of_all _ fun t => WithLp.norm_snd_le _ (u t).val)
  have hgv : MemLp (fun t => (v t).val.snd) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hv.of_le (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (ae_of_all _ fun t => WithLp.norm_snd_le _ (v t).val)
  have hflux := (PParabolic.Equation.Internal.Evolution.memLp_flux_profile_source p D b T _ hgu).sub
    (PParabolic.Equation.Internal.Evolution.memLp_flux_profile_source p D b T _ hgv)
  let R := fun t => ut t-vt t+K (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd)-F t
  have hR : MemLp R p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((hut.sub hvt).add (K.comp_memLp' hflux)).sub hF
  let _ := p.holder_conjugate.symm
  let B : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ).flip
  let L : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ :=
    B.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q (hR.toLp R)
  have heval (ψ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
      L (hψ.toLp ψ) = ∫ t, R t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    change B.lpPairing (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q (hR.toLp R) (hψ.toLp ψ) = _
    rw [B.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hR.coeFn_toLp, hψ.coeFn_toLp] with t ht hψt
    rw [ht,hψt]
    rfl
  have hdecomp (ψ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
      L (hψ.toLp ψ) =
      (∫ t, ((ut t-vt t) (ψ t)+K (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t))
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) - (∫ t, F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    obtain ⟨hi,hf⟩ := PParabolic.Equation.Internal.Evolution.source_difference_test_pairings_integrable hn p ho hb b T u v hu hv
      ut vt F hut hvt hF ψ hψ
    rw [heval]
    have hform : (fun t => R t (ψ t)) =
        (fun t => ((ut t-vt t) (ψ t)+K (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t))-F t (ψ t)) := rfl
    rw [hform, integral_sub hi hf]
  have htest : ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      (z.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ Ioo b T →
      (∀ t, 0 ≤ θ t) →
      ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => θ t.val • z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
        L (hm.toLp (fun t => θ t.val • z)) ≤ 0 := by
    intro z φ hφ hcφ hsφ hφ0 hz θ hθ hcθ hsθ hθ0 hm
    obtain ⟨hsm,hc,hs,h0,hval⟩ := Wiener.Evolution.nonneg_smooth_tensor_test_source hn p ho hb b T z
      φ hφ hcφ hsφ hφ0 hz θ hθ hcθ hsθ hθ0
    rw [hdecomp]
    exact sub_nonpos.mpr (hineq (fun y => φ y.1*θ y.2) hsm hc hs h0
      (fun t => θ t.val • z) hm hval)
  intro ψ hψ hnonneg htemp
  obtain ⟨hi,hf⟩ := PParabolic.Equation.Internal.Evolution.source_difference_test_pairings_integrable hn p ho hb b T u v hu hv
    ut vt F hut hvt hF ψ hψ
  refine ⟨hi,hf,?_⟩
  have hL := PParabolic.Equation.Internal.Evolution.nonpos_of_nonpos_smooth_tensors_source hn p ho hb b T L htest ψ hψ hnonneg htemp
  rw [hdecomp] at hL
  exact sub_nonpos.mp hL

end Wiener.Evolution
