/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.Obstacle.Penalty.RawEquation
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.Dirichlet.Comparison.OpenSetComparison
import PParabolic.Boundary.Regular.BarrierCharacterization
import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.Weak.RawEnergyAdapters
public import PParabolic.GeneralReference.Balayage
import PParabolic.Analysis.Geometry.ComparisonTopology

/-! Proof-specific lower-envelope estimate for the selected penalty family. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate

local instance instBelowEnvelopeDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

private theorem below_raw_equation_global {n : ℕ} (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (U f : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : ∀ T : ℝ, b < T →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p
        D.carrier b T U f G)
    (φ : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.GeneralReference.continuation D b)) :
    (∫ z in PParabolic.GeneralReference.continuation D b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val z) =
      ∫ z in PParabolic.GeneralReference.continuation D b, f z * φ.val z := by
  let Ω := PParabolic.GeneralReference.continuation D b
  have htimeUpper : BddAbove (Prod.snd '' tsupport φ.val) :=
    IsCompact.bddAbove_image φ.property.2.1 continuous_snd.continuousOn
  obtain ⟨B, hB⟩ := htimeUpper
  let T := max (b + 1) (B + 1)
  have hbT : b < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hφT : tsupport φ.val ⊆ PParabolic.spaceTimeCylinder D.carrier b T := by
    intro z hz
    have hzΩ := φ.property.2.2 hz
    have hzB : z.2 ≤ B := hB ⟨z, hz, rfl⟩
    exact ⟨hzΩ.1, hzΩ.2,
      lt_of_le_of_lt hzB (lt_of_lt_of_le (by linarith) (le_max_right _ _))⟩
  let φT : PParabolic.Analysis.smoothTestSubmodule
      (PParabolic.spaceTimeCylinder D.carrier b T) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, hφT⟩
  have heq := hraw T hbT φT
  have hsourceT :
      (∫ z, f z * φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        D.carrier b T) =
        ∫ z, f z * φ.val z ∂(volume.prod volume) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hφT hm)), mul_zero]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral
    p U G hφT, hsourceT] at heq
  have hweakΩ :
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val z) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
        p U G φ.val (fun hm => hz (φ.property.2.2 hm)))
  have hsourceΩ :
      (∫ z in Ω, f z * φ.val z) = ∫ z, f z * φ.val z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      (mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun hm => hz (φ.property.2.2 hm)))))
  rw [hweakΩ, hsourceΩ]
  exact heq

private theorem below_subparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSubparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSubparabolic p V v := by
  change PParabolic.IsSuperparabolic p U (fun z => -v z) at hv
  change PParabolic.IsSuperparabolic p V (fun z => -v z)
  exact PParabolic.IsSuperparabolic.restrict_open hv hV hVU

private theorem below_raw_energy_open_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} (hVU : V ⊆ U)
    {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD hDc a b hab hDU
  exact h.2.2 D hD hDc a b hab (hDU.trans hVU)

private theorem below_raw_energy_open {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)}
    {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (humeas : AEStronglyMeasurable u (volume.restrict U))
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
  refine ⟨humeas, hG.1, ?_⟩
  intro D hD hDc a b hab hDU
  have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    exact hDc.prod isCompact_Icc
  have hclosed : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hab.ne]
    exact hDU
  exact hG.2 D hD a b hab hcompact hclosed

private theorem below_noncontact_weak_solution {n : ℕ} {p : PParabolic.Exponent}
    (Ω N : Set (PParabolic.Space n × ℝ)) (hNΩ : N ⊆ Ω)
    (u v : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hrawEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω u G)
    (hglobalEq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
        ∫ z in Ω, f z * φ.val z)
    (huv : u =ᵐ[volume.restrict Ω] v)
    (hfzero : f =ᵐ[volume.restrict N] fun _ => 0) :
    PParabolic.IsWeakSolution p N v := by
  let hrawEnergyN := below_raw_energy_open_restrict hNΩ hrawEnergy
  have huvN : u =ᵐ[volume.restrict N] v :=
    ae_mono (Measure.restrict_mono hNΩ le_rfl) huv
  let henergyV := PParabolic.Equation.LocalEnergy.Weak.raw_energy_congr_ae_open hrawEnergyN huvN
  have hweak (φ : PParabolic.Analysis.smoothTestSubmodule N) :
      (∫ z in N, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val z) = 0 := by
    let φΩ : PParabolic.Analysis.smoothTestSubmodule Ω :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hNΩ⟩
    have hweakNtoΩ :
        (∫ z in N, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
          ∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φΩ.val z := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
            PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
              p u G φ.val (fun hm => hz (φ.property.2.2 hm)))
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
            PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
              p u G φΩ.val (fun hm => hz (φΩ.property.2.2 hm)))).symm
    have hsourceNtoΩ :
        (∫ z in Ω, f z * φΩ.val z) = ∫ z in N, f z * φ.val z := by
      calc
        _ = ∫ z, f z * φΩ.val z :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
            mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
              (fun hm => hz (φΩ.property.2.2 hm))))
        _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
            mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
              (fun hm => hz (φ.property.2.2 hm))))).symm
    have hrawEqN := (hglobalEq φΩ).trans hsourceNtoΩ
    have hweakRawN := hweakNtoΩ.trans hrawEqN
    calc
      _ = ∫ z in N, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z :=
        integral_congr_ae (by
          filter_upwards [huvN] with z hz
          simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz])
      _ = ∫ z in N, f z * φ.val z := hweakRawN
      _ = 0 := by
        have hzero : (fun z => f z * φ.val z) =ᵐ[volume.restrict N]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [hfzero] with z hz
          simp [hz]
        simpa using integral_congr_ae hzero
  refine ⟨henergyV.localBochnerSobolev, ⟨G, henergyV.coherent, ?_⟩⟩
  intro φ
  exact hweak φ

/-- For the fixed
continuous penalty family, the open-set comparison input proves
superparabolicity, parabolicity off contact, domination by every obstacle
majorant, and the pointwise bound by the literal balayage. (manuscript, `lem:penalty`) -/
theorem below_envelope {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψm : Measurable ψ.function) (hψcont : Continuous ψ.function)
    (hψbounds : ∀ y, 0 ≤ ψ.function y ∧ ψ.function y ≤ a)
    (hpE : PParabolic.IsEnergyExponent n p)
    (paths : ∀ _j T, b < T →
      PParabolic.FunctionSpaces.Evolution.HPath D.carrier b T)
    (raw : ℕ → PParabolic.Space n × ℝ → ℝ)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hpathUnique : ∀ j T (hT : b < T) v,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
        D.geometry.1 D.geometry.2.2.1 hpE hT 0
        (fun x t s => ((j + 1 : ℕ) : ℝ) * max (ψ.function (x, (t : ℝ)) - s) 0) v →
      v = paths j T hT)
    (hrawMeas : ∀ j, AEStronglyMeasurable (raw j)
      (volume.restrict (D.carrier ×ˢ Ioi b)))
    (hrawBounds : ∀ j y, 0 ≤ raw j y ∧ raw j y ≤ a)
    (hsections : ∀ j T (hT : b < T),
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => raw j (x, t.val)) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (paths j T hT).interior t)
    (hgradient : ∀ j,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (D.carrier ×ˢ Ioi b) (raw j) (G j))
    (henergy : ∀ j T (_hT : b < T),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T
        (raw j) (G j))
    (V : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hVcont : ∀ j, ContinuousOn (V j) (D.carrier ×ˢ Ioi b))
    (hVae : ∀ j, V j =ᵐ[volume.restrict (D.carrier ×ˢ Ioi b)] (raw j))
    (hVbounds : ∀ j z, z ∈ D.carrier ×ˢ Ioi b →
      0 ≤ V j z ∧ V j z ≤ a)
    (W : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hWrep : ∀ j z,
      W j z = if z ∈ D.carrier ×ˢ Ioi b then V j z else 0)
    (hWcont : ∀ j,
      ContinuousOn (W j) (closure D.carrier ×ˢ Ici b))
    (hWzeroFront : ∀ j z,
      z ∈ frontier D.carrier ×ˢ Ici b → W j z = 0)
    (hWzeroBottom : ∀ j z,
      z ∈ closure D.carrier ×ˢ {b} → W j z = 0) :
    ∀ j,
      PParabolic.IsSuperparabolic p (D.carrier ×ˢ Ioi b)
        (fun z => (V j z : EReal)) ∧
      PParabolic.IsPParabolic p
        {z | z ∈ D.carrier ×ˢ Ioi b ∧ ψ.function z < V j z} (V j) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
          (D.carrier ×ˢ Ioi b) ψ.function,
        ∀ z ∈ D.carrier ×ˢ Ioi b, (V j z : EReal) ≤ v z) ∧
      (∀ z : PParabolic.GeneralReference.continuation D b,
        (V j z.val : EReal) ≤ PParabolic.GeneralReference.balayage p D b ψ z) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Ioi b
  have hΩopen : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  have hrawEq (j : ℕ) (T : ℝ) (hT : b < T) :
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p
        D.carrier b T (raw j)
        (fun y => ((j + 1 : ℕ) : ℝ) * max (ψ.function y - raw j y) 0) (G j) :=
    PParabolic.Obstacle.Penalty.isRawForcedWeakSolution_of_penalty hn p hp2 D b a ha ψ.function
      hψm hψcont hψbounds ψ.compactSupport ψ.support_subset hpE paths raw G hpathUnique
      hrawBounds hsections henergy j T hT
  have hrawEnergy (j : ℕ) :
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω
        (raw j) (G j) :=
    below_raw_energy_open (hrawMeas j) (hgradient j)
  have hglobalEq (j : ℕ) :
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (raw j) (G j) φ.val z) =
          ∫ z in Ω, (((j + 1 : ℕ) : ℝ) * max (ψ.function z - raw j z) 0) * φ.val z := by
    intro φ
    exact below_raw_equation_global p D b (raw j)
      (fun z => ((j + 1 : ℕ) : ℝ) * max (ψ.function z - raw j z) 0) (G j)
      (hrawEq j) φ
  have hrawSuper (j : ℕ) : PParabolic.IsWeakSupersolution p Ω (raw j) := by
    apply (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p Ω hΩopen (raw j)).2
    refine ⟨G j, ?_⟩
    refine ⟨hrawEnergy j, ?_⟩
    intro φ hφ
    rw [hglobalEq j φ]
    apply integral_nonneg
    intro z
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (hφ z)
  have hsuper (j : ℕ) : PParabolic.IsSuperparabolic p Ω
      (fun z => (V j z : EReal)) := by
    have hae : raw j =ᵐ[volume.restrict Ω] V j := (hVae j).symm
    have hweak := PParabolic.IsWeakSupersolution.congr_ae_open p Ω hΩopen
      (raw j) (V j) (hrawSuper j) hae
    exact PParabolic.Boundary.Internal.Comparison.continuous_weak_supersolution_is_superparabolic
      hn p Ω hΩopen (V j) (hVcont j) hweak
  have hNopen (j : ℕ) :
      IsOpen {z | z ∈ Ω ∧ ψ.function z < V j z} := by
    let Nsub : Set Ω := {z | ψ.function z.val < V j z.val}
    have hVsubOn : ContinuousOn (fun z : Ω => V j z.val) Set.univ := by
      exact (hVcont j).comp (continuousOn_univ.mpr continuous_subtype_val)
        (fun z hz => z.property)
    have hVsub : Continuous (fun z : Ω => V j z.val) := continuousOn_univ.mp hVsubOn
    have hNsub : IsOpen Nsub :=
      isOpen_lt (hψcont.comp continuous_subtype_val) hVsub
    have hNimage : IsOpen (Subtype.val '' Nsub) :=
      hΩopen.isOpenMap_subtype_val Nsub hNsub
    have hNident : Subtype.val '' Nsub = {z | z ∈ Ω ∧ ψ.function z < V j z} := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hz, hlt⟩
        exact ⟨⟨z, hz⟩, hlt, rfl⟩
    rw [← hNident]
    exact hNimage
  have hNsubset (j : ℕ) : {z | z ∈ Ω ∧ ψ.function z < V j z} ⊆ Ω :=
    fun _ hz => hz.1
  have hNiff (j : ℕ) (z : PParabolic.Space n × ℝ) :
      z ∈ {y | y ∈ Ω ∧ ψ.function y < V j y} ↔
        z ∈ Ω ∧ ψ.function z < V j z := Iff.rfl
  have hparabolic (j : ℕ) : PParabolic.IsPParabolic p
      {z | z ∈ Ω ∧ ψ.function z < V j z} (V j) := by
    let N := {z | z ∈ Ω ∧ ψ.function z < V j z}
    have hNΩ : N ⊆ Ω := hNsubset j
    have hforceZero :
        (fun z => ((j + 1 : ℕ) : ℝ) * max (ψ.function z - raw j z) 0) =ᵐ[
          volume.restrict N] fun _ => 0 := by
      have hae : raw j =ᵐ[volume.restrict N] V j :=
        ae_mono (Measure.restrict_mono hNΩ le_rfl) (hVae j).symm
      filter_upwards [hae, ae_restrict_mem (hNopen j).measurableSet] with z hz hzN
      have hlt : ψ.function z < raw j z := by
        rw [hz]
        exact (hNiff j z).mp hzN |>.2
      simp [max_eq_right (le_of_lt (sub_neg.mpr hlt))]
    have hweakSol := below_noncontact_weak_solution Ω N hNΩ
      (raw j) (V j) (G j)
      (fun z => ((j + 1 : ℕ) : ℝ) * max (ψ.function z - raw j z) 0)
      (hrawEnergy j) (hglobalEq j) (hVae j).symm hforceZero
    exact ⟨(hVcont j).mono hNΩ, hweakSol⟩
  have hbelowMajorant (j : ℕ) :
      ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ.function,
        ∀ z ∈ Ω, (V j z : EReal) ≤ v z := by
    intro v hv z hz
    let N := {y | y ∈ Ω ∧ ψ.function y < V j y}
    by_cases hzN : z ∈ N
    · let T := z.2 + 1
      change z.1 ∈ D.carrier ∧ b < z.2 at hz
      have hT : b < T := by dsimp [T]; linarith [hz.2]
      have hzt : z.2 < T := by dsimp [T]; linarith
      let U := N ∩ (D.carrier ×ˢ Ioo b T)
      have hUopen : IsOpen U := (hNopen j).inter (D.geometry.1.prod isOpen_Ioo)
      have hUN : U ⊆ N := inter_subset_left
      have hUΩ : U ⊆ Ω := fun _ hy => (hUN hy).1
      have hUbdd : Bornology.IsBounded U :=
        (D.geometry.2.2.1).prod (Metric.isBounded_Ioo b T) |>.subset inter_subset_right
      have hUclosure : closure U ⊆ closure D.carrier ×ˢ Icc b T := by
        have hUQ : U ⊆ D.carrier ×ˢ Ioo b T := inter_subset_right
        have hclosureQ : closure (D.carrier ×ˢ Ioo b T) =
            closure D.carrier ×ˢ Icc b T := by
          rw [closure_prod_eq, closure_Ioo hT.ne]
        rw [← hclosureQ]
        exact closure_mono hUQ
      have hmajor (y : PParabolic.Space n × ℝ) (hy : y ∈ Ω) :
          (0 : EReal) ≤ v y ∧ (ψ.function y : EReal) ≤ v y := hv.2 y hy
      have hbd : ∀ ζ ∈ frontier U, ζ.2 < T →
          ⊥ < Filter.liminf v (𝓝[U] ζ) ∧
          Filter.limsup (fun y => (V j y : EReal)) (𝓝[U] ζ) < ⊤ ∧
          Filter.limsup (fun y => (V j y : EReal)) (𝓝[U] ζ) ≤
            Filter.liminf v (𝓝[U] ζ) := by
        intro ζ hζ hζT
        have hneBot : NeBot (𝓝[U] ζ) :=
          mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hζ)
        have hζnotU : ζ ∉ U := by
          rw [hUopen.frontier_eq] at hζ
          exact hζ.2
        have hζQ : ζ.1 ∈ closure D.carrier ∧ ζ.2 ∈ Icc b T :=
          hUclosure (frontier_subset_closure hζ)
        have hζK : ζ ∈ closure D.carrier ×ˢ Ici b :=
          ⟨hζQ.1, hζQ.2.1⟩
        have hupper : ∀ᶠ y in 𝓝[U] ζ, (V j y : EReal) ≤ (a : EReal) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact EReal.coe_le_coe_iff.mpr (hVbounds j y (hUΩ hy)).2
        have hlimsup : Filter.limsup (fun y => (V j y : EReal)) (𝓝[U] ζ) ≤ (a : EReal) :=
          Filter.limsup_le_of_le (by isBoundedDefault) hupper
        have hpos : ∀ᶠ y in 𝓝[U] ζ, (0 : EReal) ≤ v y := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact hmajor y (hUΩ hy) |>.1
        have hlimpos : (0 : EReal) ≤ Filter.liminf v (𝓝[U] ζ) :=
          Filter.le_liminf_of_le (by isBoundedDefault) hpos
        have hfirst : ⊥ < Filter.liminf v (𝓝[U] ζ) :=
          EReal.bot_lt_zero.trans_le hlimpos
        have hsecond : Filter.limsup (fun y => (V j y : EReal)) (𝓝[U] ζ) < ⊤ :=
          hlimsup.trans_lt (EReal.coe_lt_top a)
        have horder : Filter.limsup (fun y => (V j y : EReal)) (𝓝[U] ζ) ≤
            Filter.liminf v (𝓝[U] ζ) := by
          by_cases hIn : ζ ∈ Ω
          · have hζnotN : ζ ∉ N := by
              intro hζN
              have hζcyl : ζ ∈ D.carrier ×ˢ Ioo b T :=
                ⟨hζN.1.1, hζN.1.2, hζT⟩
              exact hζnotU ⟨hζN, hζcyl⟩
            have hVlimitReal : Tendsto (V j) (𝓝[U] ζ) (𝓝 (V j ζ)) :=
              (hVcont j ζ hIn).mono_left (nhdsWithin_mono ζ hUΩ)
            have hVlimit : Tendsto (fun y => (V j y : EReal)) (𝓝[U] ζ)
                (𝓝 ((V j ζ : EReal))) := by
              simpa only [Function.comp_def] using
                continuous_coe_real_ereal.continuousAt.tendsto.comp hVlimitReal
            have hcontact : V j ζ ≤ ψ.function ζ := by
              apply le_of_not_gt
              intro hlt
              exact hζnotN ⟨hIn, hlt⟩
            have hψlimReal : Tendsto ψ.function (𝓝[U] ζ) (𝓝 (ψ.function ζ)) :=
              (hψcont.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
            have hψlim : Tendsto (fun y => (ψ.function y : EReal)) (𝓝[U] ζ)
                (𝓝 ((ψ.function ζ : EReal))) :=
              continuous_coe_real_ereal.continuousAt.tendsto.comp hψlimReal
            have hψliminf := hψlim.liminf_eq
            have hψmajor : ∀ᶠ y in 𝓝[U] ζ, (ψ.function y : EReal) ≤ v y := by
              filter_upwards [self_mem_nhdsWithin] with y hy
              exact hmajor y (hUΩ hy) |>.2
            have hlimOrder := Filter.liminf_le_liminf hψmajor
            have hψle : (ψ.function ζ : EReal) ≤ Filter.liminf v (𝓝[U] ζ) := by
              rw [← hψliminf]
              exact hlimOrder
            have hwlimsup := hVlimit.limsup_eq
            rw [hwlimsup]
            exact (EReal.coe_le_coe_iff.mpr hcontact).trans hψle
          · have hzero : W j ζ = 0 := by
              by_cases hbottom : ζ.2 = b
              · apply hWzeroBottom j ζ
                exact ⟨hζQ.1, by simp [hbottom]⟩
              · have hbt : b < ζ.2 := lt_of_le_of_ne hζQ.2.1 (Ne.symm hbottom)
                have hxnot : ζ.1 ∉ D.carrier := by
                  intro hx
                  exact hIn ⟨hx, hbt⟩
                have hfront : ζ.1 ∈ frontier D.carrier := by
                  rw [D.geometry.1.frontier_eq]
                  exact ⟨hζQ.1, hxnot⟩
                exact hWzeroFront j ζ ⟨hfront, hζQ.2.1⟩
            have hWlim : Tendsto (W j) (𝓝[U] ζ) (𝓝 0) := by
              have hUK : U ⊆ closure D.carrier ×ˢ Ici b := by
                intro y hy
                exact ⟨subset_closure (hUΩ hy).1,
                  mem_Ici.mpr (le_of_lt (hUΩ hy).2)⟩
              have hWlimK : Tendsto (W j) (𝓝[closure D.carrier ×ˢ Ici b] ζ)
                  (𝓝 (W j ζ)) := hWcont j ζ hζK
              have hWlimU : Tendsto (W j) (𝓝[U] ζ) (𝓝 (W j ζ)) :=
                hWlimK.mono_left (nhdsWithin_mono ζ hUK)
              simpa [hzero] using hWlimU
            have hrep : (fun y => W j y) =ᶠ[𝓝[U] ζ] (V j) := by
              filter_upwards [self_mem_nhdsWithin] with y hy
              rw [hWrep j y, if_pos (hUΩ hy)]
            have hVzero : Tendsto (V j) (𝓝[U] ζ) (𝓝 0) := hWlim.congr' hrep
            have hVzeroE : Tendsto (fun y => (V j y : EReal)) (𝓝[U] ζ)
                (𝓝 (0 : EReal)) := by
              simpa only [Function.comp_def, EReal.coe_zero] using
                continuous_coe_real_ereal.continuousAt.tendsto.comp hVzero
            have hlimsupW := hVzeroE.limsup_eq
            rw [hlimsupW]
            exact hlimpos
        exact ⟨hfirst, hsecond, horder⟩
      have hVsub : PParabolic.IsSubparabolic p U
          (fun y => (V j y : EReal)) := by
        have hweak := hparabolic j
        have hsubWeak : PParabolic.IsWeakSubsolution p N (V j) := by
          refine ⟨hweak.2.1, ?_⟩
          rcases hweak.2.2 with ⟨H, hH, heq⟩
          exact ⟨H, hH, fun φ hφ => (heq φ).le⟩
        have hsub := PParabolic.Boundary.Internal.Comparison.continuous_weak_subsolution_is_subparabolic
          hn p N (hNopen j) (V j) hweak.1 hsubWeak
        exact below_subparabolic_restrict_open hsub hUopen hUN
      have hVsuper : PParabolic.IsSuperparabolic p U
          (fun y => (v y : EReal)) :=
        PParabolic.IsSuperparabolic.restrict_open hv.1 hUopen hUΩ
      have hzU : z ∈ U := ⟨hzN, ⟨hz.1, ⟨hz.2, hzt⟩⟩⟩
      exact PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source
        hn p (Or.inr hp2) U hUopen hUbdd (fun y => (v y : EReal))
          (fun y => (V j y : EReal)) hVsuper hVsub T hbd z hzU hzt
    · have hle : V j z ≤ ψ.function z := by
        apply le_of_not_gt
        intro hlt
        exact hzN ⟨hz, hlt⟩
      calc
        (V j z : EReal) ≤ (ψ.function z : EReal) := EReal.coe_le_coe_iff.mpr hle
        _ ≤ v z := (hv.2 z hz).2
  have hbelowReduction (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω) :
      (V j z : EReal) ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ.function z := by
    change (V j z : EReal) ≤
      ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ.function, v.val z
    refine le_iInf fun v => ?_
    exact hbelowMajorant j v.val v.property z hz
  refine fun j => ⟨hsuper j, hparabolic j, hbelowMajorant j, ?_⟩
  intro z
  change (V j z.val : EReal) ≤
    PParabolic.Analysis.Comparison.lowerRegularization Ω
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ.function) z.val
  have hregularization :=
    PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Ω hΩopen
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ.function)
  have hVlower : LowerSemicontinuousOn (fun y => (V j y : EReal)) Ω :=
    (continuous_coe_real_ereal.comp_continuousOn (hVcont j)).lowerSemicontinuousOn
  exact hregularization.2.2 (fun y => (V j y : EReal)) hVlower
    (hbelowReduction j) z.val z.property

end PParabolic.Internal.TierC.ExistsPenaltyFamilyDegenerate
