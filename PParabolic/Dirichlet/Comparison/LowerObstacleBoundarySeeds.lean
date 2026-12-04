/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.CompactBounds
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
public import PParabolic.Analysis.LipschitzBoundary
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.Poisson
import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.LateralCapData
import PParabolic.Elliptic.PoissonTimeData
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

private theorem cylinderMeasure_eq_volume_restrict_los4 {n : ℕ}
    (D : Set (PParabolic.Space n)) (a d : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a d) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  rfl

private theorem ae_eq_on_cylinder_los4 {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    {D : Set (PParabolic.Space n)} {a d : ℝ} {u v : PParabolic.Space n × ℝ → ℝ}
    (hsub : PParabolic.spaceTimeCylinder D a d ⊆ U)
    (huv : u =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict U] v) :
    u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d] v := by
  rw [cylinderMeasure_eq_volume_restrict_los4]
  exact ae_mono (Measure.restrict_mono hsub le_rfl) huv

private theorem weakSubsolution_congr_ae_los4 {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (huv : u =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict U] v)
    (hu : PParabolic.IsWeakSubsolution p U u) :
    PParabolic.IsWeakSubsolution p U v := by
  rcases hu with ⟨hSob, ⟨G, hGrad, hIneq⟩⟩
  refine ⟨?_, ⟨G, ?_, ?_⟩⟩
  · constructor
    · exact hSob.1.congr huv
    · intro D hD a d had hc hsub
      obtain ⟨z, hz, hrep⟩ := hSob.2 D hD a d had hc hsub
      have hUV := ae_eq_on_cylinder_los4 (subset_closure.trans hsub) huv
      have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hUV
      refine ⟨z, hz, ?_⟩
      filter_upwards [hrep, hsections] with t ht hs
      exact ht.trans hs
  · refine ⟨hGrad.1, ?_⟩
    intro D hD a d had hc hsub
    have hUV := ae_eq_on_cylinder_los4 (subset_closure.trans hsub) huv
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hGrad.2 D hD a d had hc hsub)) hUV (ae_eq_refl _))
  · intro φ hφ
    calc
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ y) =
          ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y := by
        apply integral_congr_ae
        filter_upwards [huv] with y hy
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
      _ ≤ 0 := hIneq φ hφ

/-- Smooth boundary data on a bounded Lipschitz open set admit a continuous
    Poisson solution under the stated exponent assumptions. -/
private theorem exists_continuous_poisson_solution_without_connectedness
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (v : PParabolic.Space n → ℝ),
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧ ContinuousOn v (closure D) ∧
      ∀ x ∈ frontier D, v x = g x := by
  have hpreg : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
    rcases lt_or_gt_of_ne hp2 with hbelow | habove
    · exact Or.inl ⟨hp, hbelow⟩
    · exact Or.inr habove
  have hreg := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hpreg
  obtain ⟨b, htrace, heq, _huniq, _htorsion⟩ :=
    PParabolic.Elliptic.Internal.Comparison.poisson_minimizer_prelim hn p D hD hDb hDl g hg
  obtain ⟨v, hvae, hvcont⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_representative_interior
    hn p hp hp2 D hD hDb hDl g hg b htrace heq hreg
  obtain ⟨vbar, hvbar, hvbarcont, hvbarTrace⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_extension
    hn p hp hp2 D hD hDb hDl g hg b htrace heq v hvae hvcont
  exact ⟨b, vbar, htrace, heq, hvbar, hvbarcont, hvbarTrace⟩

private theorem exists_lateral_boundary_seed_without_connectedness {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : ((2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val))
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a b : ℝ) (hab : a < b) (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ) (_hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (h z : EReal) ≤ u z) (δ : ℝ) (hδ : 0 < δ)
    (m : ℝ) (hm : ∀ y ∈ closure D ×ˢ Icc a b, (m : EReal) < u y)
    (x0 : PParabolic.Space n) (t0 : ℝ) (hx0 : x0 ∈ frontier D) (ht0 : t0 ∈ Icc a b) :
    ∃ v : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn v (closure D ×ˢ Icc a b) ∧
      (∃ M : ℝ, ∀ y ∈ closure D ×ˢ Icc a b, |v y| ≤ M) ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v ∧
      (∀ y ∈ closure D ×ˢ Icc a b, (v y : EReal) ≤ u y) ∧
      h (x0,t0) - δ < v (x0,t0) := by
  have hDne : D.Nonempty := by
    by_contra hne
    have heq : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [heq] at hx0
  obtain ⟨y0, hy0D⟩ := hDne
  have hx0not : x0 ∉ D := by
    rw [ho.frontier_eq] at hx0
    exact hx0.2
  have hy0x : y0 ≠ x0 := fun heq => hx0not (heq ▸ hy0D)
  have hdist : 0 < PParabolic.spatialLength (y0-x0) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    apply norm_pos_iff.mpr
    intro hz
    have hz' : y0 - x0 = 0 := by
      apply funext
      intro i
      have hi := congrArg (fun w : PParabolic.HilbertVec n => w i) hz
      simpa [PParabolic.HilbertVec.ofVec] using hi
    exact hy0x (sub_eq_zero.mp hz')
  let c : ℝ := h (x0,t0) - δ/2
  have hzU : (x0,t0) ∈ U := hKU ⟨frontier_subset_closure hx0, ht0.1, ht0.2⟩
  have hc : (c : EReal) < u (x0,t0) := by
    have hbd0 := hbd (x0,t0) (Or.inr ⟨hx0,ht0⟩)
    have hreal : c < h (x0,t0) := by dsimp [c]; linarith
    exact (EReal.coe_lt_coe_iff.mpr hreal).trans_le hbd0
  have hev : ∀ᶠ z in 𝓝 (x0,t0), (c : EReal) < u z := by
    simpa only [hU.nhdsWithin_eq hzU] using hu.1 (x0,t0) hzU (c : EReal) hc
  obtain ⟨ρ, hρ, hρball⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small (x0,t0)
    (Filter.inter_mem hev (hU.mem_nhds hzU))
  have hR0 : 0 < ρ/4 := div_pos hρ (by norm_num)
  have hη : 0 < ρ/4 := hR0
  let R : ℝ := min (ρ/4) (PParabolic.spatialLength (y0-x0)/2)
  have hR : 0 < R := lt_min hR0 (half_pos hdist)
  have hRrho : R ≤ ρ/4 := min_le_left _ _
  have hRydist : R < PParabolic.spatialLength (y0-x0) := by
    calc
      R ≤ PParabolic.spatialLength (y0-x0)/2 := min_le_right _ _
      _ < PParabolic.spatialLength (y0-x0) := half_lt_self hdist
  have hlength_closed :
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R} ⊆
        {x | PParabolic.spatialLength (x-x0) ≤ R} := by
    have hcont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-x0)) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, Function.comp_def, Pi.sub_apply, id_eq,
        PParabolic.HilbertVec.ofVecL_apply] using
        ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
    apply closure_minimal ?_ (isClosed_le hcont continuous_const)
    intro x hx
    change PParabolic.spatialLength (x-x0) < R at hx
    exact hx.le
  have hlocal : ∀ z : PParabolic.Space n × ℝ,
      PParabolic.spatialLength (z.1-x0) ≤ R → z.2 ∈ Icc (t0-ρ/4) (t0+ρ/4) →
      (c : EReal) < u z := by
    intro z hx ht
    have htabs : |z.2-t0| ≤ ρ/4 := by
      rw [abs_le]
      constructor
      · linarith [ht.1]
      · linarith [ht.2]
    have hxsq : PParabolic.spatialLength (z.1-x0)^2 ≤ (ρ/4)^2 := by
      have hnonneg : 0 ≤ PParabolic.spatialLength (z.1-x0) := by
        rw [PParabolic.Analysis.spatialLength_eq_norm]
        exact norm_nonneg _
      have hle : PParabolic.spatialLength (z.1-x0) ≤ ρ/4 := hx.trans hRrho
      exact pow_le_pow_left₀ hnonneg hle 2
    have htsq : (z.2-t0)^2 ≤ (ρ/4)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) htabs 2
    have hball : z ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,t0) ρ := by
      change Real.sqrt (PParabolic.spatialLength (z.1-x0)^2 + (z.2-t0)^2) < ρ
      apply (Real.sqrt_lt' hρ).mpr
      nlinarith only [hxsq, htsq, sq_pos_of_pos hρ]
    simpa using (hρball hball).1
  have hSnon : (closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R).Nonempty :=
    ⟨y0, subset_closure hy0D, by
      change ¬ PParabolic.spatialLength (y0-x0) < R
      exact not_lt_of_ge hRydist.le⟩
  have hScompact : IsCompact (closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) := by
    apply hb.isCompact_closure.of_isClosed_subset
    · exact isClosed_closure.sdiff (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 R)
    · exact sdiff_subset
  obtain ⟨g, hg, hg01, hgnear, hgone⟩ := PParabolic.Dirichlet.Internal.Comparison.exists_smooth_lateral_cap_datum x0 (R/2) (half_pos hR)
  have hpLower : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with ⟨hp', _⟩ | hp'
    · exact hp'
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hbase : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        nlinarith only [hnpos]
      exact hbase.trans hp'
  have hp2 : p.val ≠ 2 := by
    rcases hp with ⟨_, hbelow⟩ | habove
    · exact ne_of_lt hbelow
    · exact ne_of_gt habove
  obtain ⟨capB, capV, htrace, heq, hvae, hcapcont, hcapboundary⟩ :=
    exists_continuous_poisson_solution_without_connectedness hn p hpLower hp2
      D ho hb hl g hg
  have hgnonneg : ∀ x ∈ frontier D, 0 ≤ g x := fun x hx => (hg01 x).1
  have hcapnonneg := PParabolic.Dirichlet.Internal.Comparison.poisson_extension_nonnegative_on_closure p D ho hb hl g
    capB heq capV hvae hcapcont hcapboundary hgnonneg
  have hcappositive := PParabolic.Dirichlet.Internal.Comparison.poisson_extension_strictly_positive hn p D ho hb hl g
    capB heq capV hvae hcapcont hcapboundary hgnonneg
  have hcapzero : capV x0 = 0 := by
    obtain ⟨s, hs, hgs⟩ := hgnear
    have hxx : PParabolic.spatialLength (x0-x0) < s := by
      simpa [PParabolic.Analysis.spatialLength_eq_norm] using hs
    rw [hcapboundary x0 hx0, hgs x0 hxx]
  have hcapone : ∀ x ∈ frontier D, R/2 ≤ PParabolic.spatialLength (x-x0) → 1 ≤ capV x := by
    intro x hx hdistx
    rw [hcapboundary x hx, hgone x hdistx]
  have hSpos : ∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, 0 < capV x := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact hcappositive x hxD
    · have hxfr : x ∈ frontier D := by
        rw [ho.frontier_eq]
        exact ⟨hx.1, hxD⟩
      have hxR : R ≤ PParabolic.spatialLength (x-x0) := by
        apply le_of_not_gt
        exact hx.2
      exact lt_of_lt_of_le zero_lt_one (hcapone x hxfr (by linarith))
  have hScont : ContinuousOn capV (closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) :=
    hcapcont.mono (fun _ hx => hx.1)
  obtain ⟨xMin, hxMin, hmin⟩ := hScompact.exists_isMinOn hSnon hScont
  let β : ℝ := capV xMin
  have hβ : 0 < β := hSpos xMin hxMin
  have hβmin : ∀ x ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R, β ≤ capV x := by
    intro x hx
    exact hmin hx
  let M : ℝ := c - δ/8 - m
  obtain ⟨L, hL, hLη, A, hA, hLA, hAβ⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_lateral_cap_parameters p β (ρ/4) M hβ hη
  let Uc : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a b
  let seed : PParabolic.Space n × ℝ → ℝ := fun z =>
    c - δ/8 - A*capV z.1 - L*|z.2-t0|
  let raw : PParabolic.Space n × ℝ → ℝ := fun z =>
    -(PParabolic.Equation.Internal.Comparison.lateralTimeBarrier capB.toFun (-c) (δ/8) A L t0 z)
  have hsign := PParabolic.Elliptic.Internal.Comparison.poisson_absolute_time_kink_weak_signs p D ho hb hl capB heq
    a b (-c) (δ/8) A L t0 hab hA hL hLA
  have hrawWeak : PParabolic.IsWeakSubsolution p Uc raw := by
    simpa [raw, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using hsign.2.2.2
  have hUmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict Uc := by
    exact cylinderMeasure_eq_volume_restrict_los4 D a b
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  let μI : Measure ℝ := volume.restrict (Ioo a b)
  have hbad : μD {x | capV x ≠ capB.toFun x} = 0 := by
    exact ae_iff.mp hvae
  obtain ⟨N, hNsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hbad
  have hNgood : ∀ᵐ x ∂μD, x ∉ N := by
    rw [ae_iff]
    simpa using hNzero
  have hNprod : (μD.prod μI) {z : PParabolic.Space n × ℝ | z.1 ∈ N} = 0 := by
    change (μD.prod μI) (Prod.fst ⁻¹' N) = 0
    rw [Measure.measure_prod_null (hNmeas.preimage measurable_fst)]
    filter_upwards [hNgood] with x hx
    have hsection : (fun t : ℝ => (x,t)) ⁻¹' (Prod.fst ⁻¹' N) = (∅ : Set ℝ) := by
      ext t
      simp [hx]
    rw [hsection]
    simp
  have hNgoodSpaceTime : ∀ᵐ z ∂(μD.prod μI), z.1 ∉ N := by
    rw [ae_iff]
    simpa only [not_not] using hNprod
  have hcapProd : (fun z : PParabolic.Space n × ℝ => capV z.1) =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b]
      (fun z : PParabolic.Space n × ℝ => capB.toFun z.1) := by
    change (fun z : PParabolic.Space n × ℝ => capV z.1) =ᵐ[μD.prod μI]
      (fun z : PParabolic.Space n × ℝ => capB.toFun z.1)
    filter_upwards [hNgoodSpaceTime] with z hz
    apply not_not.mp
    intro hneq
    exact hz (hNsub hneq)
  have hcapU : (fun z : PParabolic.Space n × ℝ => capV z.1) =ᵐ[
      (volume : Measure (PParabolic.Space n × ℝ)).restrict Uc]
      (fun z : PParabolic.Space n × ℝ => capB.toFun z.1) := by
    simpa only [hUmeasure] using hcapProd
  have hrawEq : raw =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict Uc] seed := by
    filter_upwards [hcapU] with z hz
    simp only [raw, seed, PParabolic.Equation.Internal.Comparison.lateralTimeBarrier]
    rw [hz]
    ring
  have hseedWeak := weakSubsolution_congr_ae_los4 p Uc raw seed hrawEq hrawWeak
  have hseedContinuous : ContinuousOn seed (closure D ×ˢ Icc a b) := by
    have hcapfst : ContinuousOn (fun z : PParabolic.Space n × ℝ => capV z.1)
        (closure D ×ˢ Icc a b) :=
      hcapcont.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have htime : ContinuousOn (fun z : PParabolic.Space n × ℝ => |z.2-t0|)
        (closure D ×ˢ Icc a b) := by fun_prop
    change ContinuousOn (fun z : PParabolic.Space n × ℝ =>
      (c-δ/8) - A*capV z.1 - L*|z.2-t0|) _
    exact (continuousOn_const.sub (continuousOn_const.mul hcapfst)).sub
      (continuousOn_const.mul htime)
  have hseedBounded : ∃ C : ℝ, ∀ y ∈ closure D ×ˢ Icc a b, |seed y| ≤ C := by
    have hK : IsCompact (closure D ×ˢ Icc a b) := hb.isCompact_closure.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hseedContinuous
    refine ⟨C, ?_⟩
    intro y hy
    have hCy := hC y hy
    rw [Real.norm_eq_abs] at hCy
    exact hCy
  have hseedOrder : ∀ y ∈ closure D ×ˢ Icc a b, (seed y : EReal) ≤ u y := by
    intro z hz
    by_cases hnearR : PParabolic.spatialLength (z.1-x0) ≤ R ∧ z.2 ∈ Icc (t0-ρ/4) (t0+ρ/4)
    · have hcu := hlocal z hnearR.1 hnearR.2
      have hAterm : 0 ≤ A*capV z.1 := mul_nonneg hA (hcapnonneg z.1 hz.1)
      have hLterm : 0 ≤ L*|z.2-t0| := mul_nonneg hL (abs_nonneg _)
      have hseedc : seed z < c := by
        dsimp [seed]
        linarith [hδ]
      exact (EReal.coe_lt_coe_iff.mpr hseedc).le.trans hcu.le
    · have hout : seed z ≤ m := by
        by_cases htime : z.2 ∈ Icc (t0-ρ/4) (t0+ρ/4)
        · have hspace : ¬ PParabolic.spatialLength (z.1-x0) ≤ R := fun hspace => hnearR ⟨hspace, htime⟩
          have hzS : z.1 ∈ closure D \ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R := by
            constructor
            · exact hz.1
            · change ¬ PParabolic.spatialLength (z.1-x0) < R
              exact not_lt.mpr (le_of_not_ge hspace)
          have hβz := hβmin z.1 hzS
          have hterm := mul_le_mul_of_nonneg_left hβz hA
          have htarget : c-δ/8-m ≤ A*capV z.1 := by
            dsimp [M] at hAβ
            exact hAβ.trans hterm
          have htimeNonneg : 0 ≤ L*|z.2-t0| := mul_nonneg hL (abs_nonneg _)
          change c-δ/8-A*capV z.1-L*|z.2-t0| ≤ m
          linarith
        · have habs : ρ/4 ≤ |z.2-t0| := by
            by_contra hnot
            have hlt : |z.2-t0| < ρ/4 := lt_of_not_ge hnot
            have hinterval : z.2 ∈ Icc (t0-ρ/4) (t0+ρ/4) := by
              rw [abs_lt] at hlt
              constructor <;> linarith
            exact (htime hinterval).elim
          have htimeTerm : L*(ρ/4) ≤ L*|z.2-t0| :=
            mul_le_mul_of_nonneg_left habs hL
          have htarget : c-δ/8-m ≤ L*|z.2-t0| := by
            dsimp [M] at hLη
            exact hLη.trans htimeTerm
          have hAterm : 0 ≤ A*capV z.1 := mul_nonneg hA (hcapnonneg z.1 hz.1)
          change c-δ/8-A*capV z.1-L*|z.2-t0| ≤ m
          linarith
      exact (EReal.coe_le_coe_iff.mpr hout).trans (hm z hz).le
  have hgain : h (x0,t0) - δ < seed (x0,t0) := by
    have hzero := hcapzero
    dsimp [seed, c]
    rw [hzero]
    simp
    linarith
  exact ⟨seed, hseedContinuous, hseedBounded, hseedWeak, hseedOrder, hgain⟩

/-- Assuming `hu` is superparabolic, `hh` is continuous, and `hbd` places `h`
below `u` on the parabolic boundary, there is a strict compact lower bound and
continuous weak subsolution boundary seeds with the prescribed gain. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_compact_lower_bound_and_boundary_seeds {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (a b : ℝ) (hab : a < b) (hKU : closure D ×ˢ Icc a b ⊆ U)
    (u : PParabolic.Space n × ℝ → EReal) (hu : PParabolic.IsSuperparabolic p U u)
    (h : PParabolic.Space n × ℝ → ℝ) (hh : ContinuousOn h (closure D ×ˢ Icc a b))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      (h z : EReal) ≤ u z) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℝ, (∀ y ∈ closure D ×ˢ Icc a b, (m : EReal) < u y) ∧
      ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
        ∃ v : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn v (closure D ×ˢ Icc a b) ∧
          (∃ M : ℝ, ∀ y ∈ closure D ×ˢ Icc a b, |v y| ≤ M) ∧
          PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v ∧
          (∀ y ∈ closure D ×ˢ Icc a b, (v y : EReal) ≤ u y) ∧
          h z - δ < v z := by
  have hC : IsCompact (closure D ×ˢ Icc a b) := hb.isCompact_closure.prod isCompact_Icc
  obtain ⟨m, hm⟩ := PParabolic.Supersolutions.Internal.Comparison.superparabolic_compact_strict_lower_bound p U
    (closure D ×ˢ Icc a b) u hu hC hKU
  refine ⟨m, hm, ?_⟩
  intro z hz
  rcases z with ⟨x,t⟩
  rcases hz with hzbot | hzlat
  · rcases hzbot with ⟨hxcl, hta⟩
    have hta' : t = a := Set.mem_singleton_iff.mp hta
    subst t
    by_cases hxD : x ∈ D
    · obtain ⟨r, η, A, L, hr, hη, hA, hL, hηb, hrD, hnear, hAr, hflux, hLη,
          hcont, hweak, horder, hout, hgain⟩ :=
        PParabolic.Supersolutions.Internal.Comparison.exists_bottom_power_seed hn p D ho hb U hU a b hab hKU u hu h hh hbd
          x hxD δ m hδ hm
      let seed : PParabolic.Space n × ℝ → ℝ :=
        fun z => h (x,a) - δ/2 - δ/8 - PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x a A L z
      have hcont' : Continuous seed := by
        simpa [seed] using hcont
      have hbounded : ∃ C : ℝ, ∀ y ∈ closure D ×ˢ Icc a b, |seed y| ≤ C := by
        obtain ⟨C, hCbound⟩ := hC.exists_bound_of_continuousOn hcont'.continuousOn
        refine ⟨C, ?_⟩
        intro y hy
        have hy' := hCbound y hy
        rw [Real.norm_eq_abs] at hy'
        exact hy'
      refine ⟨seed, hcont'.continuousOn, hbounded,
        PParabolic.IsWeakSubsolution.Internal.mono_source hweak (subset_univ _),
        horder, ?_⟩
      simpa [seed] using hgain
    · have hxfront : x ∈ frontier D := by
        rw [ho.frontier_eq]
        exact ⟨hxcl, hxD⟩
      exact Wiener.Comparison.exists_lateral_boundary_seed_without_connectedness hn p hp D ho hb hl U hU
        a b hab hKU u hu h hh hbd δ hδ m hm x a hxfront ⟨le_rfl, hab.le⟩
  · exact Wiener.Comparison.exists_lateral_boundary_seed_without_connectedness hn p hp D ho hb hl U hU
      a b hab hKU u hu h hh hbd δ hδ m hm x t hzlat.1 hzlat.2
end Wiener.Comparison
