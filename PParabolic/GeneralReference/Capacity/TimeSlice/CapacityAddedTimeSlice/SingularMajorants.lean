/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.EarlierLargerSlice
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.Supersolutions.Properties
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.CanonicalPasteAssembly
import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauLoss.Proof
import PParabolic.Supersolutions.Majorants
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization
import PParabolic.Analysis.EssentialLowerLimit

/-! Proof-specific singular majorants for capacity added-time slices. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice


local instance instDecidableTerminalMem
    {n : ℕ} (x₀ : Space n) (ρ T : ℝ) (z : Space n × ℝ) :
    Decidable (z.1 ∈ earlierJumpBall x₀ ρ ∧ z.2 = T) :=
  Classical.propDecidable _

local instance instSingularMajorantsDecidableCarrierMem
    {n : ℕ} (D : GeneralReference.ReferenceDomain n) :
    DecidablePred (fun x : Space n => x ∈ D.carrier) :=
  fun _ => Classical.propDecidable _

/-- The singular branch's fixed-terminal majorant package for
 (arXiv:2610.26466v1, `lem:capacity-time-slice`). The value is
identified with the canonical earlier jump, including its old branch, raised
initial datum, and future semigroup sections. -/
structure SingularMajorantData {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) (x₀ : Space n) (ρ ε τ : ℝ) where
  /-- The old obstacle potential in the canonical paste for
   (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  old : Space n × ℝ → ℝ
  /-- Identification of the old branch with the obstacle potential for
   (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  old_matches_obstacle : ∀ z : GeneralReference.continuation D b,
    old z.val = GeneralReference.obstaclePotential hn p hp D b ψ z
  /-- Continuity of the old branch for 
  (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  old_continuous : ContinuousOn old (GeneralReference.continuation D b)
  /-- The raised initial datum for the selected canonical jump in
   (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  raised : FunctionSpaces.ValueLp D.carrier
  /-- Almost-everywhere formula for the raised datum in
   (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  raised_eq : (raised : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
    (fun x => if _hx : x ∈ D.carrier then
      let vT := old (x,T - τ)
      vT + (a - vT) * (earlierJumpBall x₀ (ρ + ε)).indicator (fun _ => (1 : ℝ)) x
      else 0)
  /-- The fixed future representative in the canonical paste for
   (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  future : Space n × ℝ → ℝ
  /-- The future sections are the semigroup orbit of the same raised datum in
   (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  future_sections : ∀ t : ℝ, (ht : T - τ < t) →
    (fun x => future (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D (T - τ)
        ⟨t - (T - τ), sub_nonneg.mpr (le_of_lt ht)⟩ raised
  /-- The canonical earlier jump value for 
  (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  value : Space n × ℝ → ℝ
  /-- The value is the canonical old/future paste at the selected seam for
   (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  value_eq : ∀ z, value z = if T - τ < z.2 then future z else old z
  /-- Superparabolicity of the pasted value for 
  (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  value_superparabolic :
    IsSuperparabolic p (D.carrier ×ˢ Ioi b) (fun z => (value z : EReal))
  /-- The value bounds for 
  (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  value_bounds : ∀ z ∈ D.carrier ×ˢ Ioi b, 0 ≤ value z ∧ value z ≤ a
  /-- Superparabolicity of the shifted minimum for 
  (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  majorant_superparabolic : IsSuperparabolic p (D.carrier ×ˢ Ioi b)
    (fun z => ((min a (value z + ε) : ℝ) : EReal))
  /-- The majorant bounds for 
  (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  majorant_bounds : ∀ z ∈ D.carrier ×ˢ Ioi b,
    0 ≤ min a (value z + ε) ∧ min a (value z + ε) ≤ a
  /-- Obstacle majorization for 
  (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  majorizes_obstacle : ∀ z ∈ GeneralReference.continuation D b,
    ψ.function z ≤ min a (value z + ε)
  /-- Majorization of the obstacle together with the terminal set for
   (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  majorizes_jump_obstacle : ∀ z ∈ GeneralReference.continuation D b,
    max (ψ.function z)
      (if z.1 ∈ earlierJumpBall x₀ ρ ∧ z.2 = T then a else 0) ≤
        min a (value z + ε)
  /-- Terminal contact on the original closed ball for 
  (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  reaches_height : ∀ x ∈ earlierJumpBall x₀ ρ,
    min a (value (x,T) + ε) = a
  /-- Uniform distance from the pasted value for 
  (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
  uniform_close : ∀ z ∈ D.carrier ×ˢ Ioi b,
    |min a (value z + ε) - value z| ≤ ε

private theorem singular_ereal_min (x y : ℝ) :
    ((min x y : ℝ) : EReal) = min (x : EReal) (y : EReal) := by
  by_cases hxy : x ≤ y
  · rw [min_eq_left hxy, min_eq_left (EReal.coe_le_coe_iff.mpr hxy)]
  · have hyx : y ≤ x := le_of_not_ge hxy
    rw [min_eq_right hyx, min_eq_right (EReal.coe_le_coe_iff.mpr hyx)]

/-- The restricted strong-trace argument holds on an arbitrary finite horizon. -/
private theorem singular_local_trace {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (x : Space n) (R a s S : ℝ)
    (g : FunctionSpaces.ValueLp D.carrier) (q : Space n × ℝ → ℝ)
    (hballD : ∀ r : ℝ, 0 < r → r < R →
      FunctionSpaces.quantitativePhysicalBall x r ⊆ D.carrier)
    (hbottom : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ y ∂volume.restrict (FunctionSpaces.quantitativePhysicalBall x r), a ≤ g y)
    (hsections : ∀ t : ℝ, (ht : s < t) →
      (fun y => q (y,t)) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s
          ⟨t - s, sub_nonneg.mpr (le_of_lt ht)⟩ g) :
    HasInitialTraceAtLeast x R a s S q := by
  refine ⟨(g : Space n → ℝ), ?_, Or.inl ?_⟩
  · intro r hr hrR
    exact hbottom r hr hrR
  · intro r hr hrR
    let B := FunctionSpaces.quantitativePhysicalBall x r
    let ν := volume.restrict B
    let μ := FunctionSpaces.spatialMeasure D.carrier
    have hμ : ν ≤ μ := by
      dsimp [ν, μ, FunctionSpaces.spatialMeasure]
      exact Measure.restrict_mono (hballD r hr hrR) le_rfl
    have hmem : MemLp (g : Space n → ℝ) 2 ν := (Lp.memLp g).mono_measure hμ
    let σ : ℝ → Set.Ici (0 : ℝ) := fun t => ⟨max 0 (t - s), le_max_left (0 : ℝ) _⟩
    let L : ℝ → FunctionSpaces.ValueLp D.carrier := fun t =>
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s (σ t) g
    have hσ : Continuous σ := by fun_prop
    have hL : Continuous L := (PParabolic.Equation.Evolution.continuous_homogeneousSemigroup hn p hp D s g).comp hσ
    have hLAt : ContinuousAt L s := hL.continuousAt
    have hLs : L s = g := by
      simp [L, σ, PParabolic.Equation.Evolution.homogeneousSemigroup_zero]
    have hLt : Tendsto L (𝓝 s) (𝓝 g) := by
      simpa [hLs] using hLAt.tendsto
    have hglobal : Tendsto
        (fun t => eLpNorm ((L t : Space n → ℝ) - (g : Space n → ℝ)) 2 μ)
        (𝓝 s) (𝓝 0) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm' L g).mp hLt
    have hrestricted : Tendsto
        (fun t => eLpNorm ((L t : Space n → ℝ) - (g : Space n → ℝ)) 2 ν)
        (𝓝 s) (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro e he
      have hev := (ENNReal.tendsto_nhds_zero.mp hglobal) e he
      filter_upwards [hev] with t ht
      calc
        eLpNorm ((L t : Space n → ℝ) - (g : Space n → ℝ)) 2 ν ≤
            eLpNorm ((L t : Space n → ℝ) - (g : Space n → ℝ)) 2 μ :=
          eLpNorm_mono_measure _ hμ
        _ ≤ e := ht
    have hfilter :
        PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S ≤ 𝓝 s :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s S).trans
        nhdsWithin_le_nhds
    have hrestrictedTrace := hrestricted.mono_left hfilter
    have hIoo : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
        t ∈ Ioo s S :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s S)
        self_mem_nhdsWithin
    refine ⟨hmem, hrestrictedTrace.congr' ?_⟩
    filter_upwards [hIoo] with t ht
    have hst : s < t := ht.1
    have htime : σ t = ⟨t - s, sub_nonneg.mpr (le_of_lt hst)⟩ := by
      apply Subtype.ext
      dsimp [σ]
      rw [max_eq_right (sub_nonneg.mpr (le_of_lt hst))]
    have hlocalSection :
        (fun y => q (y,t)) =ᵐ[ν] (L t : Space n → ℝ) := by
      have hsec := hsections t hst
      have hsecν := ae_mono hμ hsec
      filter_upwards [hsecν] with y hy
      simpa [L, htime] using hy
    have hdiffSection :
        (fun y => q (y,t) - g y) =ᵐ[ν]
          (fun y => (L t : Space n → ℝ) y - g y) :=
      hlocalSection.sub EventuallyEq.rfl
    exact (eLpNorm_congr_ae hdiffSection).symm

private theorem singular_old_obstacle_le {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) (hψcont : Continuous ψ.function)
    (v u : Space n × ℝ → ℝ)
    (hmatch : ∀ z : GeneralReference.continuation D b,
      v z.val = GeneralReference.obstaclePotential hn p hp D b ψ z)
    (hvu : ∀ z ∈ D.carrier ×ˢ Ioi b, v z ≤ u z) :
    ∀ z ∈ GeneralReference.continuation D b, ψ.function z ≤ u z := by
  let U : Set (Space n × ℝ) := D.carrier ×ˢ Ioi b
  have hUopen : IsOpen U := D.geometry.1.prod isOpen_Ioi
  have hψlsc : LowerSemicontinuousOn (fun z => (ψ.function z : EReal)) U :=
    (continuous_coe_real_ereal.comp_continuousOn hψcont.continuousOn).lowerSemicontinuousOn
  have hψred (z : Space n × ℝ) (hz : z ∈ U) :
      (ψ.function z : EReal) ≤
        Supersolutions.Comparison.pointwiseReduction p U ψ.function z := by
    change (ψ.function z : EReal) ≤
      ⨅ w : Supersolutions.Comparison.pointwiseMajorants p U ψ.function, w.val z
    refine le_iInf fun w => ?_
    exact (w.property.2 z hz).2
  have henv := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hUopen
    (Supersolutions.Comparison.pointwiseReduction p U ψ.function)
  have hψbal : ∀ z : GeneralReference.continuation D b,
      (ψ.function z.val : EReal) ≤ GeneralReference.balayage p D b ψ z := by
    intro z
    change (ψ.function z.val : EReal) ≤
      Analysis.Comparison.lowerRegularization U
        (Supersolutions.Comparison.pointwiseReduction p U ψ.function) z.val
    exact henv.2.2 _ hψlsc (by
      intro y hy
      exact hψred y hy)
      z.val (by simpa [U, GeneralReference.continuation] using z.property)
  have hmatchFun : (fun z : GeneralReference.continuation D b => v z.val) =
      GeneralReference.obstaclePotential hn p hp D b ψ := by
    funext z
    exact hmatch z
  have hOldBal := (GeneralReference.obstaclePotential_characterization hn p hp D b ψ
      (fun z : GeneralReference.continuation D b => v z.val)).mpr hmatchFun
  intro z hz
  have hle : (ψ.function z : EReal) ≤ (v z : EReal) := by
    calc
      (ψ.function z : EReal) ≤ GeneralReference.balayage p D b ψ ⟨z, hz⟩ :=
        hψbal ⟨z, hz⟩
      _ = (v z : EReal) := (hOldBal ⟨z, hz⟩).symm
  have hreal : ψ.function z ≤ v z := EReal.coe_le_coe_iff.mp hle
  have hzU : z ∈ U := by simpa [U, GeneralReference.continuation] using hz
  exact hreal.trans (hvu z hzU)

private structure SingularCanonicalAssembly {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b t a : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) (x₀ : Space n) (R : ℝ) where
  old : Space n × ℝ → ℝ
  old_matches_obstacle : ∀ z : GeneralReference.continuation D b,
    old z.val = GeneralReference.obstaclePotential hn p hp D b ψ z
  old_continuous : ContinuousOn old (GeneralReference.continuation D b)
  raised : FunctionSpaces.ValueLp D.carrier
  raised_eq : (raised : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
    (fun x => if _hx : x ∈ D.carrier then
      let vT := old (x,t)
      vT + (a - vT) * (earlierJumpBall x₀ R).indicator (fun _ => (1 : ℝ)) x
      else 0)
  future : Space n × ℝ → ℝ
  future_isPparabolic : IsPParabolic p (D.carrier ×ˢ Ioi t) future
  future_bounds : ∀ z ∈ D.carrier ×ˢ Ioi t, 0 ≤ future z ∧ future z ≤ a
  future_sections : ∀ s : ℝ, (hs : t < s) →
    (fun x => future (x,s)) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D t
        ⟨s - t, sub_nonneg.mpr (le_of_lt hs)⟩ raised
  value : Space n × ℝ → ℝ
  value_eq : value = fun z => if t < z.2 then future z else old z
  value_superparabolic : IsSuperparabolic p (D.carrier ×ˢ Ioi b)
    (fun z => (value z : EReal))
  value_bounds : ∀ z ∈ D.carrier ×ˢ Ioi b,
    0 ≤ old z ∧ old z ≤ value z ∧ value z ≤ a

private theorem singular_canonical_assembly_of_glue {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b t a : ℝ)
    (hbt : b < t) (ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (hψt : ∀ z ∈ tsupport ψ.function, z.2 < t)
    (x₀ : Space n) (R : ℝ)
    (hF : earlierJumpBall x₀ R ⊆ D.carrier) :
    Nonempty (SingularCanonicalAssembly hn p hp D b t a ψ x₀ R) := by
  classical
  obtain ⟨v, _f, g, hmatch, hvcont, _hzero, _hweakOld, _hvbounds,
      _hsuperOld, _hOff, _hf, hgFormula, _hfgBounds, _hboundary,
      _hsemInitial, _hsemCont, _hsemContraction, _hsemLaw,
      _Sg, _Vg, _Kg, _Qg, _hSgT, _hSgcont, _hSgray, _hVgmeas,
      _hVgloc, _hVgcoh, _hQgmem, _hQgval, _hQggrad, _hVgfinite,
      _hVgbounds, _hKgmem, _hKgenergy, _hWzero,
      q, hq, _hqV, hqBounds, hqSections, _G0, _hG0coh, _hG0finite,
      Ureal, hUeq, hUsuper, _hUae, _hUzero, hUbounds, _hUlim, _hUforc⟩ :=
    PParabolic.Internal.TierC.CapacityAddedTimeSlice.canonical_glue hn p hp D b t a hbt ha ψ hψcont hψa hψt
      x₀ R hF
  exact ⟨v, hmatch, hvcont, g,
    by simpa only [earlierJumpBall] using hgFormula,
    q, hq, hqBounds, hqSections, Ureal, hUeq, hUsuper, hUbounds⟩

/-- For singular Wiener exponents, choose one plateau-loss constant, then for each small radius enlargement choose one earlier jump and a canonical majorant. The selected time shift makes the loss at most `ε`, uniformly over the original closed ball. (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem singular_majorants {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (hpc : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : GeneralReference.ReferenceDomain n) (b T a : ℝ),
      b < T → 0 ≤ a →
      ∀ (ψ : GeneralReference.ObstacleDatum D b),
      Continuous ψ.function → (∀ z, ψ.function z ≤ a) →
      (∀ z ∈ tsupport ψ.function, z.2 < T) →
      ∀ (x₀ : Space n) (ρ : ℝ),
      earlierJumpBall x₀ ρ ⊆ D.carrier →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        IsCompact (earlierJumpBall x₀ (ρ + ε)) ∧
        earlierJumpBall x₀ (ρ + ε) ⊆ D.carrier ∧
        ∃ τ : ℝ, 0 < τ ∧ τ < ε ∧ τ < T - b ∧
          (∀ z ∈ tsupport ψ.function, z.2 < T - τ) ∧
          C * ((τ / (ε / 2) ^ p.val) ^ (1 / (2 - p.val))) ≤ ε ∧
          Nonempty (SingularMajorantData hn p hp D b T a ψ x₀ ρ ε τ) := by
  classical
  obtain ⟨C, hC, hplateau⟩ :=
    PParabolic.Internal.TierB.exists_plateau_loss hn p hpc
  refine ⟨C, hC, ?_⟩
  intro D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  obtain ⟨ε₀, hε₀, hgeometry⟩ :=
    earlier_larger_jump hn p hp D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀'
  obtain ⟨hcompact, hFε, hchoose⟩ := hgeometry ε hε hε₀'
  have h2p : 0 < 2 - p.val := sub_pos.mpr hpc
  have hp0 : 0 < p.val := by
    rcases hp with ⟨hpLower, _⟩ | hpUpper
    · have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hfrac : 0 < 2 * (n : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith
    · linarith
  have hR : 0 < ε / 2 := by positivity
  have hRpow : 0 < (ε / 2) ^ p.val := Real.rpow_pos_of_pos hR _
  have hεC : 0 < ε / C := div_pos hε hC
  have hcapPow : 0 < (ε / C) ^ (2 - p.val) :=
    Real.rpow_pos_of_pos hεC _
  let cap : ℝ := (ε / 2) ^ p.val * (ε / C) ^ (2 - p.val)
  have hcap : 0 < cap := by dsimp [cap]; exact mul_pos hRpow hcapPow
  let η : ℝ := min ε cap
  have hη : 0 < η := by dsimp [η]; exact lt_min hε hcap
  obtain ⟨τ, hτ, hτη, hτε, hτbottom, hψshift, _hdata⟩ := hchoose η hη
  have hτcap : τ < cap := by
    dsimp [η] at hτη
    exact lt_of_lt_of_le hτη (min_le_right _ _)
  have hratio : τ / (ε / 2) ^ p.val < (ε / C) ^ (2 - p.val) := by
    apply (div_lt_iff₀ hRpow).2
    simpa [cap, mul_comm] using hτcap
  have hlossPow :
      (τ / (ε / 2) ^ p.val) ^ (1 / (2 - p.val)) ≤ ε / C := by
    calc
      (τ / (ε / 2) ^ p.val) ^ (1 / (2 - p.val)) ≤
          ((ε / C) ^ (2 - p.val)) ^ (1 / (2 - p.val)) :=
        Real.rpow_le_rpow (by positivity) hratio.le (by positivity)
      _ = ε / C := by
        simpa using Real.rpow_rpow_inv (le_of_lt hεC) (ne_of_gt h2p)
  have hloss : C * ((τ / (ε / 2) ^ p.val) ^ (1 / (2 - p.val))) ≤ ε := by
    calc
      C * ((τ / (ε / 2) ^ p.val) ^ (1 / (2 - p.val))) ≤ C * (ε / C) :=
        mul_le_mul_of_nonneg_left hlossPow hC.le
      _ = ε := by field_simp [ne_of_gt hC]
  have hs : b < T - τ := by linarith
  have hsT : T - τ < T := by linarith
  let S : ℝ := T + 1
  have hTs : T < S := by dsimp [S]; linarith
  have hsS : T - τ < S := hsT.trans hTs
  -- At the chosen seam, reuse the canonical jump assembly to obtain its future
  -- continuous solution and raised datum for the endpoint loss estimate.
  let assembly := Classical.choice
    (singular_canonical_assembly_of_glue hn p hp D b (T - τ) a
      hs ha ψ hψcont hψa hψshift x₀ (ρ + ε) hFε)
  let v := assembly.old
  have hmatch := assembly.old_matches_obstacle
  have hvcont := assembly.old_continuous
  let g := assembly.raised
  have hgFormula := assembly.raised_eq
  let q := assembly.future
  have hq := assembly.future_isPparabolic
  have hqBounds := assembly.future_bounds
  have hqSections := assembly.future_sections
  let Ureal := assembly.value
  have hUeq : Ureal = fun z => if T - τ < z.2 then q z else v z := by
    simpa [Ureal, q, v] using assembly.value_eq
  have hUsuper := assembly.value_superparabolic
  have hUbounds := assembly.value_bounds
  have hvalueBounds : ∀ z ∈ D.carrier ×ˢ Ioi b, 0 ≤ Ureal z ∧ Ureal z ≤ a := by
    intro z hz
    have hbounds := hUbounds z hz
    exact ⟨le_trans hbounds.1 hbounds.2.1, hbounds.2.2⟩
  have hvalueObstacle : ∀ z ∈ GeneralReference.continuation D b,
      ψ.function z ≤ Ureal z :=
    singular_old_obstacle_le hn p hp D b ψ hψcont v Ureal hmatch
      (fun z hz => (hUbounds z hz).2.1)
  have hlargerBall (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ)
      (r : ℝ) (hr : 0 < r) (hrε : r ≤ ε / 2) :
      FunctionSpaces.quantitativePhysicalBall x r ⊆
        earlierJumpBall x₀ (ρ + ε) :=
    singular_inner_ball_subset x₀ x ρ ε r hε hr hx hrε
  have hballD (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ)
      (r : ℝ) (hr : 0 < r) (hrε : r ≤ ε / 2) :
      FunctionSpaces.quantitativePhysicalBall x r ⊆ D.carrier :=
    (hlargerBall x hx r hr hrε).trans hFε
  have hbottom (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ)
      (r : ℝ) (hr : 0 < r) (hrε : r < ε / 2) :
      ∀ᵐ y ∂volume.restrict (FunctionSpaces.quantitativePhysicalBall x r),
        a ≤ g y := by
    let B := FunctionSpaces.quantitativePhysicalBall x r
    let μ := FunctionSpaces.spatialMeasure D.carrier
    have hμ : volume.restrict B ≤ μ := by
      dsimp [B, μ, FunctionSpaces.spatialMeasure]
      exact Measure.restrict_mono (hballD x hx r hr hrε.le) le_rfl
    have hformula := ae_mono hμ hgFormula
    have hBmeas : MeasurableSet B :=
      (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x r).measurableSet
    filter_upwards [hformula, ae_restrict_mem hBmeas] with y hyFormula hyB
    have hyD : y ∈ D.carrier := hballD x hx r hr hrε.le hyB
    have hyFε : y ∈ earlierJumpBall x₀ (ρ + ε) :=
      hlargerBall x hx r hr hrε.le hyB
    have hyRaised : g y = a := by
      rw [hyFormula]
      simp only [dif_pos hyD]
      simp only [earlierJumpBall]
      have hyFε' : y ∈ HilbertVec.toVec ''
          Metric.closedBall (HilbertVec.ofVec x₀) (ρ + ε) := by
        simpa [earlierJumpBall] using hyFε
      rw [Set.indicator_of_mem hyFε']
      ring
    simp [hyRaised]
  have hglobal : IsOpen (D.carrier ×ˢ Ioi (T - τ)) := D.geometry.1.prod isOpen_Ioi
  have hqWeak : IsWeakSupersolution p (D.carrier ×ˢ Ioi (T - τ)) q := by
    rcases hq with ⟨hqcont, hlocal, G, hG, hres⟩
    refine ⟨hlocal, G, hG, ?_⟩
    intro φ hφ
    exact (hres φ).ge
  have hlocalWeak (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ) :
      IsWeakSupersolution p
        (FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) S) q := by
    let V := FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) S
    have hVopen : IsOpen V :=
      (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x (ε / 2)).prod isOpen_Ioo
    have hVU : V ⊆ D.carrier ×ˢ Ioi (T - τ) := by
      rintro ⟨y,t⟩ ⟨hy, hst, htS⟩
      exact ⟨hballD x hx (ε / 2) (by positivity) le_rfl hy, hst⟩
    exact IsWeakSupersolution.restrict_open p _ V hglobal hVopen hVU q hqWeak
  have hlocalBounds (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ) :
      ∀ᵐ z ∂volume.restrict
        (FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) S),
        0 ≤ q z ∧ q z ≤ a := by
    let V := FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) S
    have hVopen : IsOpen V :=
      (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x (ε / 2)).prod isOpen_Ioo
    filter_upwards [ae_restrict_mem hVopen.measurableSet] with z hz
    have hzD := hballD x hx (ε / 2) (by positivity) le_rfl hz.1
    exact hqBounds z ⟨hzD, hz.2.1⟩
  have hlocalTrace (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ) :
      HasInitialTraceAtLeast x (ε / 2) a (T - τ) S q := by
    have hballD' : ∀ r : ℝ, 0 < r → r < ε / 2 →
        FunctionSpaces.quantitativePhysicalBall x r ⊆ D.carrier :=
      fun r hr hrε => hballD x hx r hr hrε.le
    exact singular_local_trace hn p hp D x (ε / 2) a (T - τ) S g q
      hballD' (hbottom x hx) hqSections
  have hreach : ∀ x ∈ earlierJumpBall x₀ ρ,
      min a (Ureal (x,T) + ε) = a := by
    intro x hx
    by_cases ha0 : a = 0
    · have hxD : x ∈ D.carrier := hF hx
      have hTdom : (x,T) ∈ D.carrier ×ˢ Ioi b := ⟨hxD, hbT⟩
      have hbounds := hvalueBounds (x,T) hTdom
      have hvalue0 : Ureal (x,T) = 0 := by linarith [hbounds.1, hbounds.2]
      rw [ha0, hvalue0]
      exact min_eq_left (by linarith)
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have htrace := hlocalTrace x hx
      have hbound : ∃ M : ℝ, ∀ᵐ z ∂volume.restrict
          (FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) S),
          0 ≤ q z ∧ q z ≤ M := ⟨a, hlocalBounds x hx⟩
      have hTloc : T - τ < T ∧ T < S := ⟨hsT, hTs⟩
      have hspatialZero : spatialLength (0 : Space n) = 0 := by
        simp [Analysis.spatialLength_eq_norm]
      have hxBall : x ∈ FunctionSpaces.quantitativePhysicalBall x (ε / 2) := by
        change spatialLength (x - x) < ε / 2
        rw [sub_self, hspatialZero]
        exact hR
      let z : FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) S :=
        ⟨(x,T), ⟨hxBall, hTloc⟩⟩
      have hzRadius : spatialLength (z.val.1 - x) ≤ (ε / 2) / 2 := by
        change spatialLength (x - x) ≤ (ε / 2) / 2
        rw [sub_self, hspatialZero]
        positivity
      have hplateauAt := hplateau x (ε / 2) a (T - τ) S hR haPos hsS q
        (hlocalWeak x hx) hbound htrace z hzRadius
      have hQopen : IsOpen
          (FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) S) :=
        (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x (ε / 2)).prod isOpen_Ioo
      have hqAt : ContinuousAt q (x,T) := by
        have hzGlobal : (x,T) ∈ D.carrier ×ˢ Ioi (T - τ) := ⟨hF hx, hsT⟩
        have hQsub :
            FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) S ⊆
              D.carrier ×ˢ Ioi (T - τ) := by
          rintro ⟨y,t⟩ ⟨hy, hst, htS⟩
          exact ⟨hballD x hx (ε / 2) (by positivity) le_rfl hy, hst⟩
        have hmem := Filter.mem_of_superset (hQopen.mem_nhds z.property) hQsub
        exact (hq.1 (x,T) hzGlobal).continuousAt hmem
      have hQopenCylinder : IsOpen
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x (ε / 2)) (T - τ) S) := by
        simpa [spaceTimeCylinder] using hQopen
      have hcanonCylinder :=
        PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x (ε / 2)) (T - τ) S)
          hQopenCylinder q z hqAt
      have hpoint :
          a - C * ((τ / (ε / 2) ^ p.val) ^ (1 / (2 - p.val))) ≤ q (x,T) := by
        have hcoerce := hplateauAt
        rw [hcanonCylinder] at hcoerce
        simpa [z] using EReal.coe_le_coe_iff.mp hcoerce
      have hUeqT : Ureal (x,T) = q (x,T) := by
        rw [hUeq]
        simp [hsT]
      have hUlower : a - ε ≤ Ureal (x,T) := by
        rw [hUeqT]
        linarith
      have hcontact : a ≤ Ureal (x,T) + ε := by linarith
      exact min_eq_left hcontact
  refine ⟨hcompact, hFε, ⟨τ, hτ, hτε, hτbottom, hψshift, hloss, ?_⟩⟩
  refine ⟨⟨v, hmatch, hvcont, g,
    by simpa only [earlierJumpBall] using hgFormula,
    q, hqSections, Ureal, congrFun hUeq,
    hUsuper, hvalueBounds, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hUopen : IsOpen (D.carrier ×ˢ Ioi b) := D.geometry.1.prod isOpen_Ioi
    have hshift :=
      PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source
        p (D.carrier ×ˢ Ioi b) Ureal hUsuper ε
    have hconst := PParabolic.IsSuperparabolic.const p
      (D.carrier ×ˢ Ioi b) hUopen a
    have hmin := PParabolic.IsSuperparabolic.min hconst hshift
    have hcoerce :
        (fun z => ((min a (Ureal z + ε) : ℝ) : EReal)) =
          (fun z => min (a : EReal) ((Ureal z + ε : ℝ) : EReal)) := by
      funext z
      rw [singular_ereal_min, EReal.coe_add]
    rw [hcoerce]
    exact hmin
  · intro z hz
    have h := hvalueBounds z hz
    exact ⟨le_min ha (add_nonneg h.1 hε.le), min_le_left _ _⟩
  · intro z hz
    have hψ := hvalueObstacle z hz
    exact le_min (hψa z) (hψ.trans (le_add_of_nonneg_right hε.le))
  · intro z hz
    have hψ := hvalueObstacle z hz
    have hmaxLeft : ψ.function z ≤ min a (Ureal z + ε) :=
      le_min (hψa z) (hψ.trans (le_add_of_nonneg_right hε.le))
    have hdom : z ∈ D.carrier ×ˢ Ioi b := by
      simpa [GeneralReference.continuation] using hz
    have hbounds := hvalueBounds z hdom
    have hWnonneg : 0 ≤ min a (Ureal z + ε) :=
      le_min ha (add_nonneg hbounds.1 hε.le)
    have hsecond :
        (if z.1 ∈ earlierJumpBall x₀ ρ ∧ z.2 = T then a else 0) ≤
          min a (Ureal z + ε) := by
      by_cases hterm : z.1 ∈ earlierJumpBall x₀ ρ ∧ z.2 = T
      · have hcontact := hreach z.1 hterm.1
        have hcontact' : a ≤ min a (Ureal (z.1,T) + ε) := by
          exact le_min le_rfl (min_eq_left_iff.mp hcontact)
        have hset : z.1 ∈ earlierJumpBall x₀ ρ ∧ z.2 = T :=
          ⟨hterm.1, hterm.2⟩
        have hzEq : z = (z.1,T) := Prod.ext rfl hterm.2
        rw [if_pos hset]
        rw [hzEq]
        exact hcontact'
      · simpa [hterm] using hWnonneg
    exact max_le hmaxLeft hsecond
  · exact hreach
  · intro z hz
    have h := hvalueBounds z hz
    have hWlo : Ureal z ≤ min a (Ureal z + ε) :=
      le_min h.2 (le_add_of_nonneg_right hε.le)
    have hWhi : min a (Ureal z + ε) ≤ Ureal z + ε := min_le_right _ _
    apply abs_le.mpr
    constructor <;> linarith


end PParabolic.Internal.TierC.CapacityAddedTimeSlice
