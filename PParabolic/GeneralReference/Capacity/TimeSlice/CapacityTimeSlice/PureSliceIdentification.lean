/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.Balayage
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Analysis.Topology.ZeroExtension
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.ContractionCoherence
import PParabolic.GeneralReference.Continuation.ZeroReferenceValues

/-! Proof-specific identification of the pure time-slice balayage. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set Filter MeasureTheory
open PParabolic.GeneralReference
open PParabolic.FunctionSpaces
open PParabolic.FunctionSpaces.Evolution
open PParabolic.Internal.TierC
open Classical
open scoped Topology ENNReal ContDiff

namespace PParabolic.Internal.TierC.CapacityTimeSlice

private theorem selected_path_section {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : ReferenceDomain n) (T c : ℝ) (hTc : T < c)
    (g : ValueLp D.carrier) (t : PParabolic.FunctionSpaces.Evolution.Time T c) :
    (PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hTc).interior t =
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
        ⟨t.val - T, Set.mem_Ici.mpr (sub_nonneg.mpr (Set.mem_Ioo.mp t.property).1.le)⟩ g := by
  have ht : T < t.val ∧ t.val < c := Set.mem_Ioo.mp t.property
  let τ : Set.Ici (0 : ℝ) := ⟨t.val - T, Set.mem_Ici.mpr (sub_nonneg.mpr ht.1.le)⟩
  let H : ℝ := T + τ.val + 1
  let K : ℝ := max c H
  have hTH : T < H := by
    have hτ : 0 ≤ τ.val := τ.property
    dsimp [H]
    linarith
  have hTK : T < K := lt_of_lt_of_le hTc (le_max_left _ _)
  have hcK : c ≤ K := le_max_left _ _
  have hHK : H ≤ K := le_max_right _ _
  let tc : ClosedTime T c := ⟨t.val, ht.1.le, ht.2.le⟩
  let tK : ClosedTime T K := ⟨t.val, tc.property.1, le_trans tc.property.2 hcK⟩
  let tH : ClosedTime T H :=
    ⟨T + τ.val, le_add_of_nonneg_right τ.property, by dsimp [H]; linarith⟩
  have hcompatC := PParabolic.Equation.Evolution.homogeneousPath_compatible hn p hp D T c K hTc hcK g tc
  have hcompatH := PParabolic.Equation.Evolution.homogeneousPath_compatible hn p hp D T H K hTH hHK g tH
  have htval : t.val = T + τ.val := by dsimp [τ]; ring
  have htK : tK.val = tH.val := by simp [tK, tH, htval]
  have hleft :
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hTc tc =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g K hTK tK := by
    simpa [tK] using hcompatC
  have hright :
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g H hTH tH =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g K hTK
          ⟨tH.val, tH.property.1, le_trans tH.property.2 hHK⟩ := by
    simpa [tH] using hcompatH
  have htc : PParabolic.FunctionSpaces.Evolution.Time.toClosed t = tc := by
    apply Subtype.ext
    rfl
  change PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g c hTc
      (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = _
  rw [htc, hleft]
  change PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g K hTK tK =
    PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g H hTH tH
  calc
    PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g K hTK tK =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g K hTK
          ⟨tH.val, tH.property.1, le_trans tH.property.2 hHK⟩ := by
            congr 1
            apply Subtype.ext
            exact htK
    _ = PParabolic.Equation.Evolution.homogeneousPath hn p hp D T g H hTH tH := hright.symm

/-! This theorem combines the cutoff class limits, pointwise lower comparisons, earlier shifted majorants, and the raw future pair for one selected path. -/

/-- Using the established lower and upper comparisons and the fixed raw future pair, identify one real representative of the literal balayage, its zero past, all positive-time path sections, and the joint zero-extension class. -/
theorem pure_zero_identification {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n) (T : ℝ)
    (hT : T ∈ Ioo d.bottom d.top)
    (F : Set (PParabolic.Space n))
    (hK : d.compactSet = F ×ˢ ({T} : Set ℝ))
    (g : ValueLp d.domain.carrier)
    (_hg : (g : PParabolic.Space n → ℝ) =ᵐ[spatialMeasure d.domain.carrier]
      F.indicator (fun _ => d.height))
    (fminus fplus : ℕ → ValueLp d.domain.carrier)
    (hminusLimit : Tendsto fminus atTop (𝓝 g))
    (hplusLimit : Tendsto fplus atTop (𝓝 g))
    (lower : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hlowerSections : ∀ j, ∀ t : ClosedTime T d.top,
      (fun x => lower j (x,t.val)) =ᵐ[spatialMeasure d.domain.carrier]
        (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T
          ⟨t.val - T, sub_nonneg.mpr t.property.1⟩ (fminus j) :
            PParabolic.Space n → ℝ))
    (hlowerComparison : ∀ j z,
      z ∈ d.domain.carrier ×ˢ Ioo T d.top →
        (lower j z : EReal) ≤
          Analysis.Comparison.lowerRegularization
            (continuation d.domain d.bottom)
            (Supersolutions.Comparison.pointwiseReduction p
              (continuation d.domain d.bottom) (compactObstacle d).function) z)
    (upper : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hupperSections : ∀ j, ∀ t : ClosedTime T d.top,
      (fun x => upper j (x,t.val)) =ᵐ[spatialMeasure d.domain.carrier]
        (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T
          ⟨t.val - T, sub_nonneg.mpr t.property.1⟩ (fplus j) :
            PParabolic.Space n → ℝ))
    (δ : ℕ → ℝ) (W : ℕ → PParabolic.Space n × ℝ → EReal)
    (hδ : ∀ j, 0 < δ j ∧ δ j < 1 / ((j : ℝ) + 1))
    (hW : ∀ j,
      W j ∈ Supersolutions.Comparison.pointwiseMajorants p
        (continuation d.domain d.bottom) (compactObstacle d).function ∧
      ∀ z ∈ continuation d.domain d.bottom,
        W j z = if z.2 + δ j ≤ T then 0 else
          if z.2 + δ j ≤ d.top then (upper j (z.1,z.2 + δ j) : EReal) else
            (d.height + 1 / ((j : ℝ) + 1) : EReal))
    (Z : Time T d.top → DirichletSpace hn p d.domain.geometry.1 d.domain.geometry.2.2.1)
    (V : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → HilbertVec n)
    (hraw : Equation.LocalEnergy.Weak.HasEnergyOn p d.domain.carrier T d.top V G ∧
      Equation.LocalEnergy.Weak.IsLocalWeakSolution p d.domain.carrier T d.top V G ∧
      (∀ᵐ t ∂timeMeasure T d.top,
        (fun x => V (x,t.val)) =ᵐ[spatialMeasure d.domain.carrier]
            ((PParabolic.Equation.Evolution.homogeneousPath hn p hp d.domain T g d.top hT.2).interior t :
              PParabolic.Space n → ℝ) ∧
          (fun x => G (x,t.val)) =ᵐ[spatialMeasure d.domain.carrier]
            (Z t).gradientLp) ∧
      ∀ᵐ y ∂Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier T d.top,
        0 ≤ V y ∧ V y ≤ d.height) :
    ∃ B : PParabolic.Space n × ℝ → ℝ,
      (∀ z : continuation d.domain d.bottom,
        (B z.val : EReal) = GeneralReference.balayage p d.domain d.bottom (compactObstacle d) z) ∧
      (∀ x ∈ d.domain.carrier, ∀ t ∈ Ioc d.bottom T, B (x,t) = 0) ∧
      (∀ t : Time T d.top,
        (fun x => B (x,t.val)) =ᵐ[spatialMeasure d.domain.carrier]
          ((PParabolic.Equation.Evolution.homogeneousPath hn p hp d.domain T g d.top hT.2).interior t :
            PParabolic.Space n → ℝ)) ∧
      B =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom d.top]
        (fun y => if T < y.2 then V y else 0) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := continuation d.domain d.bottom
  let U : Set (PParabolic.Space n × ℝ) := d.domain.carrier ×ˢ Ioo T d.top
  let C : Set (PParabolic.Space n × ℝ) := d.domain.carrier ×ˢ Ioo d.bottom d.top
  let ψ := compactObstacle d
  let P := PParabolic.Equation.Evolution.homogeneousPath hn p hp d.domain T g d.top hT.2
  have hT' : d.bottom < T ∧ T < d.top := Set.mem_Ioo.mp hT
  have hDopen : IsOpen d.domain.carrier := d.domain.geometry.1
  have hΩopen : IsOpen Ω := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact hDopen.prod isOpen_Ioi
  have hFsub : F ⊆ d.domain.carrier := by
    intro x hx
    have hz : (x,T) ∈ d.compactSet := by rw [hK]; exact ⟨hx, rfl⟩
    exact (d.subset hz).1
  have hψle : ∀ z, ψ.function z ≤ d.height := by
    intro z
    by_cases hz : z ∈ d.compactSet
    · simp [ψ, compactObstacle, hz]
    · simp [ψ, compactObstacle, hz, d.height_pos.le]
  obtain ⟨B, hBformula, hBsuper, _hBweak, hBnonneg, hBbound, _hBzero,
      _hBstrip, _hBp⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p hp d.domain d.bottom ψ
  have hBupper : ∀ z ∈ Ω, B z ≤ d.height := hBbound d.height hψle
  let Bext : PParabolic.Space n × ℝ → ℝ := fun z => if z ∈ Ω then B z else 0
  have hBextlsc : LowerSemicontinuous Bext := by
    exact PParabolic.Analysis.lowerSemicontinuous_zeroExtension_of_isOpen_of_nonneg Ω hΩopen B hBsuper.1
      (fun z hz => hBnonneg z hz)
  have hBextmeas : Measurable Bext := hBextlsc.measurable

  have hcoh := PParabolic.Internal.TierC.CapacityTimeSlice.contraction_coherence hn p hp d.domain T
  have hcontract := hcoh.2.2.1
  have hrec : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := δ) tendsto_const_nhds hrec
      (Filter.Eventually.of_forall fun j => le_of_lt (hδ j).1)
      (Filter.Eventually.of_forall fun j => le_of_lt (hδ j).2)

  have hupperPoint : ∀ j z, z ∈ Ω → (B z : EReal) ≤ W j z := by
    intro j z hz
    have hreg :=
      PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Ω
        hΩopen (Supersolutions.Comparison.pointwiseReduction p Ω ψ.function)
    have hred :
        Supersolutions.Comparison.pointwiseReduction p Ω ψ.function z ≤ W j z := by
      change (⨅ w : Supersolutions.Comparison.pointwiseMajorants p Ω ψ.function,
        w.val z) ≤ W j z
      exact iInf_le_of_le ⟨W j, (hW j).1⟩ le_rfl
    calc
      (B z : EReal) = GeneralReference.balayage p d.domain d.bottom ψ ⟨z,hz⟩ :=
        (hBformula ⟨z,hz⟩)
      _ = Analysis.Comparison.lowerRegularization Ω
          (Supersolutions.Comparison.pointwiseReduction p Ω ψ.function) z := rfl
      _ ≤ Supersolutions.Comparison.pointwiseReduction p Ω ψ.function z := hreg.2.1 z hz
      _ ≤ W j z := hred

  have hBpast : ∀ x ∈ d.domain.carrier, ∀ t ∈ Ioo d.bottom T, B (x,t) = 0 := by
    intro x hx t ht
    have hsmall : ∀ᶠ j : ℕ in atTop, (1 : ℝ) / ((j : ℝ) + 1) < T - t :=
      hrec.eventually (Iio_mem_nhds (sub_pos.mpr ht.2))
    obtain ⟨j, hj⟩ := hsmall.exists
    have htΩ : (x,t) ∈ Ω := ⟨hx, ht.1⟩
    have htime : t + δ j ≤ T := by linarith [(hδ j).2]
    have hWzero : W j (x,t) = 0 := by
      rw [(hW j).2 (x,t) htΩ]
      simp [htime]
    have hle := hupperPoint j (x,t) htΩ
    have hnonneg := hBnonneg (x,t) htΩ
    have hleR : B (x,t) ≤ 0 := by
      have := hle.trans_eq (by rw [hWzero])
      exact EReal.coe_le_coe_iff.mp this
    linarith

  have hBseam : ∀ x ∈ d.domain.carrier, B (x,T) = 0 := by
    intro x hx
    let z : PParabolic.Space n × ℝ := (x,T)
    have hzΩ : z ∈ Ω := ⟨hx, hT.1⟩
    by_contra hne
    have hpositive : 0 < B z := lt_of_le_of_ne (hBnonneg z hzΩ) (Ne.symm hne)
    have hLSC := hBsuper.1 z hzΩ
    have hevent : ∀ᶠ y in 𝓝[Ω] z, (0 : EReal) < (B y : EReal) :=
      hLSC 0 (EReal.coe_lt_coe_iff.mpr hpositive)
    rw [hΩopen.nhdsWithin_eq hzΩ] at hevent
    let r : ℕ → ℝ := fun j => (T - d.bottom) / ((j : ℝ) + 2)
    have hrec' : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
      have heq :
          (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) =
            (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) ∘ (fun j => j + 1) := by
        funext j
        change (1 : ℝ) / ((j : ℝ) + 2) =
          (1 : ℝ) / ((↑(j + 1) : ℝ) + 1)
        congr 1
        exact_mod_cast (show j + 2 = (j + 1) + 1 by omega)
      rw [heq]
      exact hrec.comp (tendsto_add_atTop_nat 1)
    have hr : Tendsto r atTop (𝓝 0) := by
      simpa [r, div_eq_mul_inv] using tendsto_const_nhds.mul hrec'
    have htend : Tendsto (fun j : ℕ => (x, T - r j)) atTop (𝓝 z) := by
      have htime : Tendsto (fun j : ℕ => T - r j) atTop (𝓝 T) := by
        simpa using tendsto_const_nhds.sub hr
      simpa only [z, nhds_prod_eq] using (tendsto_const_nhds.prodMk_nhds htime)
    have hposEventually : ∀ᶠ j : ℕ in atTop, (0 : EReal) < (B (x,T-r j) : EReal) :=
      htend.eventually hevent
    have hpastEventually : ∀ᶠ j : ℕ in atTop, B (x,T-r j) = 0 := by
      filter_upwards with j
      have hrpos : 0 < r j := by
        dsimp [r]
        exact div_pos (sub_pos.mpr hT'.1) (by positivity)
      have hrsmall : r j < T - d.bottom := by
        dsimp [r]
        have hj : (1 : ℝ) < (j : ℝ) + 2 := by
          have : (1 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
          linarith
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [hT'.1]
      apply hBpast x hx (T-r j)
      exact ⟨by linarith, by linarith⟩
    have hfalse : ∀ᶠ j : ℕ in atTop, False := by
      filter_upwards [hposEventually, hpastEventually] with j hpast hzero
      rw [hzero] at hpast
      exact (EReal.coe_lt_coe_iff.mp hpast).false
    obtain ⟨_, hfalse⟩ := hfalse.exists
    exact hfalse.elim

  have hBzero : ∀ x ∈ d.domain.carrier, ∀ t ∈ Ioc d.bottom T, B (x,t) = 0 := by
    intro x hx t ht
    rcases Set.mem_Ioc.mp ht with ⟨htlo, htupper⟩
    rcases lt_or_eq_of_le htupper with hlt | heq
    · exact hBpast x hx t ⟨htlo, hlt⟩
    · subst t
      exact hBseam x hx

  let μ := spatialMeasure d.domain.carrier
  have hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, spatialMeasure]
    exact isFiniteMeasure_restrict.mpr d.domain.geometry.2.2.1.measure_lt_top.ne
  letI := hμfinite
  have hBextEq (t : Time T d.top) :
      (fun x => Bext (x,t.val)) =ᵐ[μ] (fun x => B (x,t.val)) := by
    filter_upwards [ae_restrict_mem hDopen.measurableSet] with x hx
    have hxt : (x,t.val) ∈ Ω := ⟨hx, lt_trans hT'.1 (Set.mem_Ioo.mp t.property).1⟩
    simp [Bext, hxt]
  have hBsecMem (t : Time T d.top) :
      MemLp (fun x => Bext (x,t.val)) 2 μ := by
    have hmeas : Measurable (fun x => Bext (x,t.val)) :=
      hBextmeas.comp (continuous_id.prodMk continuous_const).measurable
    have hsm : AEStronglyMeasurable (fun x => Bext (x,t.val)) μ := by
      simpa [μ, spatialMeasure] using hmeas.aestronglyMeasurable.restrict
    have ht : T < t.val ∧ t.val < d.top := Set.mem_Ioo.mp t.property
    have hbounded : ∀ᵐ x ∂μ, Bext (x,t.val) ∈ Icc 0 d.height := by
      filter_upwards [ae_restrict_mem hDopen.measurableSet] with x hx
      have hxΩ : (x,t.val) ∈ Ω := ⟨hx, lt_trans hT'.1 ht.1⟩
      simp only [Bext, if_pos hxΩ]
      exact ⟨hBnonneg (x,t.val) hxΩ, hBupper (x,t.val) hxΩ⟩
    exact MeasureTheory.memLp_of_bounded hbounded hsm 2

  have hpathSemigroup (t : Time T d.top) :
      P.interior t = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T
        ⟨t.val - T, Set.mem_Ici.mpr
          (sub_nonneg.mpr (Set.mem_Ioo.mp t.property).1.le)⟩ g := by
    simpa [P] using selected_path_section hn p hp d.domain T d.top hT'.2 g t

  have hBsection (t : Time T d.top) :
      (fun x => B (x,t.val)) =ᵐ[spatialMeasure d.domain.carrier]
        (P.interior t : PParabolic.Space n → ℝ) := by
    have ht : T < t.val ∧ t.val < d.top := Set.mem_Ioo.mp t.property
    let τ : Set.Ici (0 : ℝ) := ⟨t.val - T,
      Set.mem_Ici.mpr (sub_nonneg.mpr ht.1.le)⟩
    let bcls : ValueLp d.domain.carrier :=
      (hBsecMem t).toLp (fun x => Bext (x,t.val))
    have hLip : LipschitzWith 1 (fun q : ValueLp d.domain.carrier =>
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ q) := by
      apply LipschitzWith.of_dist_le_mul
      intro f q
      simpa [dist_eq_norm] using hcontract τ f q
    have hminusSeq : Tendsto
        (fun j => PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ (fminus j))
        atTop (𝓝 (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ g)) :=
      hLip.continuous.tendsto g |>.comp hminusLimit
    have hτval : Tendsto (fun j : ℕ => t.val + δ j - T) atTop
        (𝓝 (t.val - T)) := by
      have hsum : Tendsto (fun j : ℕ => t.val + δ j) atTop (𝓝 (t.val + 0)) :=
        tendsto_const_nhds.add hδlim
      simpa [sub_eq_add_neg] using hsum.sub tendsto_const_nhds
    let τj : ℕ → Set.Ici (0 : ℝ) := fun j =>
      ⟨t.val + δ j - T, Set.mem_Ici.mpr (by linarith [(hδ j).1, ht.1])⟩
    have hτj : Tendsto τj atTop (𝓝 τ) :=
      tendsto_subtype_rng.mpr hτval
    have htimeSeq : Tendsto
        (fun j => PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) g)
        atTop (𝓝 (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ g)) :=
      (hcoh.2.1 g).continuousAt.tendsto.comp hτj
    have hplusSeq : Tendsto
        (fun j => PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) (fplus j))
        atTop (𝓝 (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ g)) := by
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hε2 : 0 < ε / 2 := by positivity
      filter_upwards
        [hplusLimit.eventually (Metric.ball_mem_nhds g hε2),
          htimeSeq.eventually (Metric.ball_mem_nhds
            (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ g) hε2)]
        with j hdata htime
      have hdata' : dist
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) (fplus j))
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) g) < ε / 2 := by
        apply lt_of_le_of_lt ?_ (Metric.mem_ball.mp hdata)
        simpa [dist_eq_norm] using hcontract (τj j) (fplus j) g
      have htime' : dist
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) g)
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ g) < ε / 2 :=
        Metric.mem_ball.mp htime
      calc
        dist (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) (fplus j))
            (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ g) ≤
          dist (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) (fplus j))
              (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) g) +
            dist (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) g)
              (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ g) := dist_triangle _ _ _
        _ < ε := by linarith

    have hlowOrder : ∀ᶠ j : ℕ in atTop,
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ (fminus j) ≤ bcls := by
      filter_upwards with j
      let tc : ClosedTime T d.top :=
        ⟨t.val, le_of_lt ht.1, le_of_lt ht.2⟩
      let lf : PParabolic.Space n → ℝ := fun x => lower j (x,t.val)
      have hlfmem : MemLp lf 2 μ :=
        (MeasureTheory.memLp_congr_ae (hlowerSections j tc)).2
          (MeasureTheory.Lp.memLp
            (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ (fminus j)))
      have hlfclass : hlfmem.toLp lf =
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ (fminus j) :=
        MeasureTheory.Lp.ext (hlfmem.coeFn_toLp.trans (hlowerSections j tc))
      have horderAE : (hlfmem.toLp lf) ≤ᵐ[μ] bcls := by
        filter_upwards [hlfmem.coeFn_toLp, (hBsecMem t).coeFn_toLp,
          hBextEq t, ae_restrict_mem hDopen.measurableSet] with x hlf hB hBext hx
        rw [hlf, hB, hBext]
        have hpoint := hlowerComparison j (x,t.val)
          ⟨hx, ⟨ht.1, ht.2⟩⟩
        have hBal :
            Analysis.Comparison.lowerRegularization Ω
              (Supersolutions.Comparison.pointwiseReduction p Ω ψ.function) (x,t.val) =
                (B (x,t.val) : EReal) := by
          simpa [GeneralReference.balayage, Ω, ψ] using
            (hBformula ⟨(x,t.val), ⟨hx, lt_trans hT'.1 ht.1⟩⟩).symm
        exact EReal.coe_le_coe_iff.mp (hpoint.trans_eq hBal)
      have horder : hlfmem.toLp lf ≤ bcls := by
        rw [← MeasureTheory.Lp.coeFn_le]
        exact horderAE
      rw [hlfclass] at horder
      exact horder

    have hupperOrder : ∀ᶠ j : ℕ in atTop,
        bcls ≤ PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) (fplus j) := by
      have hsmall : ∀ᶠ j : ℕ in atTop, δ j < d.top - t.val :=
        hδlim.eventually (Iio_mem_nhds (sub_pos.mpr ht.2))
      filter_upwards [hsmall] with j hj
      let tc : ClosedTime T d.top :=
        ⟨t.val + δ j, le_of_lt (by linarith [ht.1, (hδ j).1]), le_of_lt (by linarith)⟩
      let uf : PParabolic.Space n → ℝ := fun x => upper j (x,t.val + δ j)
      have hufmem : MemLp uf 2 μ :=
        (MeasureTheory.memLp_congr_ae (hupperSections j tc)).2
          (MeasureTheory.Lp.memLp
            (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) (fplus j)))
      have hufclass : hufmem.toLp uf =
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T (τj j) (fplus j) :=
        MeasureTheory.Lp.ext (hufmem.coeFn_toLp.trans (hupperSections j tc))
      have horderAE : bcls ≤ᵐ[μ] hufmem.toLp uf := by
        filter_upwards [(hBsecMem t).coeFn_toLp, hufmem.coeFn_toLp,
          hBextEq t, ae_restrict_mem hDopen.measurableSet] with x hB huf hBext hx
        rw [hB, huf, hBext]
        have hΩz : (x,t.val) ∈ Ω := ⟨hx, lt_trans hT'.1 ht.1⟩
        have hBtoW := hupperPoint j (x,t.val) hΩz
        have hWformula := (hW j).2 (x,t.val) hΩz
        have hnot : ¬t.val + δ j ≤ T := by linarith [ht.1, (hδ j).1]
        have htop : t.val + δ j ≤ d.top := le_of_lt (by linarith)
        rw [hWformula, if_neg hnot, if_pos htop] at hBtoW
        exact EReal.coe_le_coe_iff.mp hBtoW
      have horder : bcls ≤ hufmem.toLp uf := by
        rw [← MeasureTheory.Lp.coeFn_le]
        exact horderAE
      rw [hufclass] at horder
      exact horder

    haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
    have hlowB : PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ g ≤ bcls :=
      tendsto_le_of_eventuallyLE hminusSeq tendsto_const_nhds hlowOrder
    have hBup : bcls ≤ PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ g :=
      tendsto_le_of_eventuallyLE tendsto_const_nhds hplusSeq hupperOrder
    have hclass : bcls = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp d.domain T τ g :=
      le_antisymm hBup hlowB
    have hpath := hpathSemigroup t
    have hclassPath : bcls = P.interior t := hclass.trans hpath.symm
    have hclassAE := MeasureTheory.Lp.ext_iff.mp hclassPath
    have hBfunP : (fun x => Bext (x,t.val)) =ᵐ[μ]
        (P.interior t : PParabolic.Space n → ℝ) := by
      filter_upwards [(hBsecMem t).coeFn_toLp, hclassAE] with x hx hy
      exact hx.symm.trans hy
    filter_upwards [hBextEq t, hBfunP] with x hx hy
    exact hx.symm.trans hy

  refine ⟨B, ?_, hBzero, hBsection, ?_⟩
  · intro z
    exact hBformula z
  · let A : Set (PParabolic.Space n × ℝ) := {z | T < z.2}
    let J : PParabolic.Space n × ℝ → ℝ := fun y => if T < y.2 then V y else 0
    have hCopen : IsOpen C := hDopen.prod isOpen_Ioo
    have hCmeas : MeasurableSet C := hCopen.measurableSet
    have hAmeas : MeasurableSet A := by
      exact measurableSet_lt measurable_const measurable_snd
    have hBfuture : AEStronglyMeasurable
        (fun y : PParabolic.Space n × Time T d.top => Bext (y.1,y.2.val))
        (spaceTimeMeasure d.domain.carrier T d.top) := by
      have hm : AEStronglyMeasurable Bext
          (Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier T d.top) := by
        rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
        exact hBextmeas.aestronglyMeasurable.restrict
      rw [← Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure
        d.domain.carrier T d.top] at hm
      have hemb := Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
        (n := n) T d.top
      exact hemb.aestronglyMeasurable_map_iff.mp hm
    have hVfuture : AEStronglyMeasurable
        (fun y : PParabolic.Space n × Time T d.top => V (y.1,y.2.val))
        (spaceTimeMeasure d.domain.carrier T d.top) := by
      have hm := hraw.1.value_memLp.aestronglyMeasurable
      rw [← Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure
        d.domain.carrier T d.top] at hm
      have hemb := Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime
        (n := n) T d.top
      exact hemb.aestronglyMeasurable_map_iff.mp hm
    have hsections : ∀ᵐ t ∂timeMeasure T d.top,
        ∀ᵐ x ∂μ, Bext (x,t.val) = V (x,t.val) := by
      filter_upwards [hraw.2.2.1] with t ht
      filter_upwards [hBsection t, ht.1, ae_restrict_mem hDopen.measurableSet]
        with x hB hV hx
      have hxΩ : (x,t.val) ∈ Ω :=
        ⟨hx, lt_trans hT'.1 (Set.mem_Ioo.mp t.property).1⟩
      have hext : Bext (x,t.val) = B (x,t.val) := by simp [Bext, hxΩ]
      exact hext.trans (hB.trans hV.symm)
    have hprod :=
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections
        hBfuture hVfuture hsections
    have hfutureAE : Bext =ᵐ[Equation.LocalEnergy.Weak.cylinderMeasure
        d.domain.carrier T d.top] V := by
      exact (Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff
        (D := d.domain.carrier) (b := T) (T := d.top)
        (P := fun y => Bext y = V y)).mp hprod
    have hset : C ∩ A = d.domain.carrier ×ˢ Ioo T d.top := by
      ext z
      simp only [C, A, mem_inter_iff, mem_prod, mem_Ioo, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hx,hb,htop⟩,hTt⟩
        exact ⟨hx,hTt,htop⟩
      · rintro ⟨hx,hTt,htop⟩
        exact ⟨⟨hx,lt_trans hT'.1 hTt,htop⟩,hTt⟩
    have hrestrict :
        (Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier d.bottom d.top).restrict A =
          Equation.LocalEnergy.Weak.cylinderMeasure d.domain.carrier T d.top := by
      rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict, PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict, Measure.restrict_restrict]
      rw [inter_comm, hset]
      all_goals exact hAmeas
    have hfutureRestricted : ∀ᵐ y ∂(Equation.LocalEnergy.Weak.cylinderMeasure
        d.domain.carrier d.bottom d.top).restrict A, Bext y = V y := by
      rw [hrestrict]
      exact hfutureAE
    have hCmem : ∀ᵐ y ∂Equation.LocalEnergy.Weak.cylinderMeasure
        d.domain.carrier d.bottom d.top, y ∈ C := by
      rw [PParabolic.GeneralReference.cylinderMeasure_eq_volume_restrict]
      exact ae_restrict_mem hCmeas
    have hfutureOnA : ∀ᵐ y ∂(Equation.LocalEnergy.Weak.cylinderMeasure
        d.domain.carrier d.bottom d.top).restrict A, B y = J y := by
      filter_upwards [hfutureRestricted, ae_restrict_of_ae hCmem,
        ae_restrict_mem hAmeas] with y hBV hC hA
      rcases hC with ⟨hx,hbt,htop⟩
      have hyΩ : y ∈ Ω := ⟨hx,hbt⟩
      have hBext : Bext y = B y := by simp [Bext, hyΩ]
      have hyt : T < y.2 := by simpa [A] using hA
      have hJeq : J y = V y := by simp [J, hyt]
      exact hBext.symm.trans (hBV.trans hJeq.symm)
    have hcomplement : ∀ᵐ y ∂(Equation.LocalEnergy.Weak.cylinderMeasure
        d.domain.carrier d.bottom d.top).restrict Aᶜ, B y = J y := by
      filter_upwards [ae_restrict_of_ae hCmem, ae_restrict_mem hAmeas.compl] with y hC hA
      rcases hC with ⟨hx,hbt,htop⟩
      have hnot : ¬ T < y.2 := by simpa [A] using hA
      have hyt : y.2 ≤ T := le_of_not_gt hnot
      have hzero := hBzero y.1 hx y.2 ⟨hbt,hyt⟩
      simp [J, hnot, hzero]
    exact ae_of_ae_restrict_of_ae_restrict_compl A hfutureOnA hcomplement

end PParabolic.Internal.TierC.CapacityTimeSlice
