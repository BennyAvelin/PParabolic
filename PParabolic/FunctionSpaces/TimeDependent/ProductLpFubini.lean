/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.LpSections
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete


/-! Equal-exponent product Lp and iterated Bochner Lp, in spatial-first order. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace Wiener

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem ae_sections_of_ae_product {P : α × β → Prop}
    (h : ∀ᵐ z ∂μ.prod ν, P z) : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, P (x, t) := by
  exact Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

/-- A product Lp class gives an actual iterated Lp class with its spatial sections. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_iteratedLp_sections [SecondCountableTopology E] [IsSeparable μ]
    (p : PParabolic.Exponent) (f : Lp E p.q (μ.prod ν)) :
    ∃ g : Lp (Lp E p.q μ) p.q ν,
      ∀ᵐ t ∂ν, (g t : α → E) =ᵐ[μ] fun x => f (x, t) := by
  obtain ⟨g, hg, hsec⟩ := PParabolic.Analysis.Internal.exists_lp_sections p (f : α × β → E) (Lp.memLp f)
  refine ⟨hg.toLp g, ?_⟩
  filter_upwards [hg.coeFn_toLp, hsec] with t ht hs
  rw [ht]
  exact hs

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
/-- An iterated Lp class is uniquely determined by its almost-everywhere sections. -/
private theorem iteratedLp_eq_of_sections (p : PParabolic.Exponent)
    (f : Lp E p.q (μ.prod ν)) (g h : Lp (Lp E p.q μ) p.q ν)
    (hg : ∀ᵐ t ∂ν, (g t : α → E) =ᵐ[μ] fun x => f (x, t))
    (hh : ∀ᵐ t ∂ν, (h t : α → E) =ᵐ[μ] fun x => f (x, t)) : g = h := by
  apply Lp.ext
  filter_upwards [hg, hh] with t hgt hht
  exact Lp.ext (hgt.trans hht.symm)

/-- The section correspondence preserves the exact target norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections (p : PParabolic.Exponent)
    (f : Lp E p.q (μ.prod ν)) (g : Lp (Lp E p.q μ) p.q ν)
    (hsec : ∀ᵐ t ∂ν, (g t : α → E) =ᵐ[μ] fun x => f (x, t)) : ‖g‖ = ‖f‖ := by
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) p.pos.ne').mp
  rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p g, PParabolic.Analysis.Internal.lp_norm_rpow_integral p f]
  have henergy : Integrable (fun z : α × β => ‖f z‖ ^ p.val) (μ.prod ν) := by
    have h := (Lp.memLp f).norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by simpa only [PParabolic.Exponent.q_toReal] using h)
  calc
    (∫ t, ‖g t‖ ^ p.val ∂ν) = ∫ t, ∫ x, ‖f (x, t)‖ ^ p.val ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hsec] with t ht
      rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p (g t)]
      exact integral_congr_ae (ht.fun_comp fun y => ‖y‖ ^ p.val)
    _ = ∫ z, ‖f z‖ ^ p.val ∂μ.prod ν := (integral_prod_symm _ henergy).symm

private theorem exists_productLp_linearIsometry [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [IsSeparable μ] (p : PParabolic.Exponent) :
    ∃ i : Lp E p.q (μ.prod ν) →ₗᵢ[ℝ] Lp (Lp E p.q μ) p.q ν,
      ∀ f, ∀ᵐ t ∂ν, (i f t : α → E) =ᵐ[μ] fun x => f (x, t) := by
  classical
  have hex := PParabolic.FunctionSpaces.Internal.exists_iteratedLp_sections (μ := μ) (ν := ν) (E := E) p
  let s : Lp E p.q (μ.prod ν) → Lp (Lp E p.q μ) p.q ν := fun f => (hex f).choose
  have hs (f) : ∀ᵐ t ∂ν, (s f t : α → E) =ᵐ[μ] fun x => f (x, t) := (hex f).choose_spec
  let i : Lp E p.q (μ.prod ν) →ₗᵢ[ℝ] Lp (Lp E p.q μ) p.q ν :=
    { toFun := s
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hs (f + g), hs f, hs g, Lp.coeFn_add (s f) (s g),
          ae_sections_of_ae_product (Lp.coeFn_add f g)] with t hfg hf hg hout hprod
        simp only [Pi.add_apply] at hout
        rw [hout]
        apply Lp.ext
        filter_upwards [hfg, hf, hg, Lp.coeFn_add (s f t) (s g t), hprod]
          with x hfgx hfx hgx houtx hprodx
        simp only [Pi.add_apply] at houtx hprodx
        rw [houtx, hfx, hgx, hfgx, hprodx]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hs (c • f), hs f, Lp.coeFn_smul c (s f),
          ae_sections_of_ae_product (Lp.coeFn_smul c f)] with t hcf hf hout hprod
        change s (c • f) t = (c • s f) t
        simp only [Pi.smul_apply] at hout
        rw [hout]
        apply Lp.ext
        filter_upwards [hcf, hf, Lp.coeFn_smul c (s f t), hprod]
          with x hcfx hfx houtx hprodx
        simp only [Pi.smul_apply] at houtx hprodx
        rw [houtx, hfx, hcfx, hprodx]
      norm_map' := fun f => PParabolic.FunctionSpaces.Internal.norm_eq_of_lp_sections p f (s f) (hs f) }
  exact ⟨i, hs⟩

private theorem surjective_of_sections [NormedSpace ℝ E] [CompleteSpace E]
    (p : PParabolic.Exponent)
    (i : Lp E p.q (μ.prod ν) →ₗᵢ[ℝ] Lp (Lp E p.q μ) p.q ν)
    (hsec : ∀ f, ∀ᵐ t ∂ν, (i f t : α → E) =ᵐ[μ] fun x => f (x, t)) :
    Function.Surjective i := by
  classical
  -- Completeness makes the isometric range closed. Lp induction then reduces
  -- surjectivity to time indicators with arbitrary spatial Lp values.
  have hclosed : IsClosed (Set.range i) :=
    i.isometry.antilipschitz.isClosed_range i.isometry.uniformContinuous
  intro g
  apply Lp.induction (p := p.q) ENNReal.ofReal_ne_top
    (fun v => v ∈ Set.range i) ?_ ?_ hclosed g
  · intro c s hs hνs
    -- This uses one fixed spatial representative; no joint evaluation map
    -- on the entire inner Lp space is asserted to be measurable.
    let u : α × β → E := (Prod.snd ⁻¹' s).indicator (fun z => c z.1)
    have hu : MemLp u p.q (μ.prod ν) :=
      ((Lp.memLp c).comp_fst ν).indicator (hs.preimage measurable_snd).nullMeasurableSet
    refine ⟨hu.toLp u, ?_⟩
    apply Lp.ext
    filter_upwards [hsec (hu.toLp u),
      ae_sections_of_ae_product hu.coeFn_toLp,
      (indicatorConstLp_coeFn (p := p.q) (hs := hs) (hμs := hνs.ne) (c := c))]
      with t ht hu_t hind
    rw [Lp.simpleFunc.coe_indicatorConst, hind]
    by_cases hts : t ∈ s
    · rw [Set.indicator_of_mem hts]
      apply Lp.ext
      filter_upwards [ht, hu_t] with x htx hux
      have hm : (x, t) ∈ Prod.snd ⁻¹' s := hts
      simpa only [u, Set.indicator_of_mem hm] using htx.trans hux
    · rw [Set.indicator_of_notMem hts]
      apply Lp.ext
      filter_upwards [ht, hu_t, Lp.coeFn_zero (E := E) (p := p.q) (μ := μ)]
        with x htx hux hxzero
      have hm : (x, t) ∉ Prod.snd ⁻¹' s := hts
      simpa only [u, Set.indicator_of_notMem hm, hxzero, Pi.zero_apply] using htx.trans hux
  · intro f g hf hg _ hfr hgr
    obtain ⟨a, ha⟩ := hfr
    obtain ⟨b, hb⟩ := hgr
    exact ⟨a + b, by rw [map_add, ha, hb]⟩

/-- Equal finite exponents identify product Lp with iterated Bochner Lp.
The identification preserves the actual spatial sections for every product class. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [IsSeparable μ] (p : PParabolic.Exponent) :
    ∃ e : Lp E p.q (μ.prod ν) ≃ₗᵢ[ℝ] Lp (Lp E p.q μ) p.q ν,
      ∀ f, ∀ᵐ t ∂ν, (e f t : α → E) =ᵐ[μ] fun x => f (x, t) := by
  obtain ⟨i, hi⟩ := Wiener.exists_productLp_linearIsometry (μ := μ) (ν := ν) (E := E) p
  refine ⟨LinearIsometryEquiv.ofSurjective i (Wiener.surjective_of_sections p i hi), ?_⟩
  exact hi

/-- Both directions of the isometric correspondence have the required spatial sections. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsSeparable μ] (p : PParabolic.Exponent) :
    ∃ e : Lp E p.q (μ.prod ν) ≃ₗᵢ[ℝ] Lp (Lp E p.q μ) p.q ν,
      (∀ f, ∀ᵐ t ∂ν, (e f t : α → E) =ᵐ[μ] fun x => f (x, t)) ∧
      (∀ g, ∀ᵐ t ∂ν, (g t : α → E) =ᵐ[μ] fun x => e.symm g (x, t)) := by
  obtain ⟨e, he⟩ := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp (μ := μ) (ν := ν) (E := E) p
  refine ⟨e, he, fun g => ?_⟩
  simpa only [LinearIsometryEquiv.apply_symm_apply] using he (e.symm g)

end Wiener

namespace Wiener.Evolution

/-- On the source cylinder, boundedness supplies finite spatial measure and the
Euclidean Borel sigma algebra supplies separability. Time finiteness is internal.
The target can in particular be the physical Euclidean gradient carrier. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : Bornology.IsBounded D) (b T : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : PParabolic.Exponent) :
    ∃ e : Lp E p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
        Lp (Lp E p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      (∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (e f t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x, t)) ∧
      (∀ g, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (g t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => e.symm g (x, t)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsSeparable (PParabolic.FunctionSpaces.spatialMeasure D) := inferInstance
  exact PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse p

end Wiener.Evolution

noncomputable section
section
open MeasureTheory
open scoped ContDiff ENNReal
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
  {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
namespace PParabolic.FunctionSpaces.Internal.Evolution
/-- A fixed scalar space-time Fubini isometry for the finite-horizon source
construction. Its choice is independent of all smooth tests and profiles. -/
noncomputable def scalarSpaceTimeLpEquivIteratedLp
    (b T : ℝ) :
    Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≃ₗᵢ[ℝ]
      Lp (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  Classical.choose
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      hb b T (E := ℝ) p)

end PParabolic.FunctionSpaces.Internal.Evolution
end

section
open MeasureTheory
open scoped ContDiff ENNReal
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
  {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
namespace PParabolic.FunctionSpaces.Internal.Evolution
theorem scalarSpaceTimeLpEquivIteratedLp_ae_sections
    (b T : ℝ) (f : Lp ℝ p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp (n := n) (p := p)
        (D := D) (hb := hb) b T f t : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x, t) := by
  exact (Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      hb b T (E := ℝ) p)).1 f

end PParabolic.FunctionSpaces.Internal.Evolution
end
end
