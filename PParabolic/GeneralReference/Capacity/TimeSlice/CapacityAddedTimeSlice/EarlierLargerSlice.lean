/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.ObstaclePotential
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.Supersolutions.API.HasInitialTraceAtLeast
import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.CanonicalPasteAssembly
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.JumpDatum
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization

/-! Proof-specific construction of the earlier larger slice for capacity arguments. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

/-- The Euclidean closed ball used for the earlier and larger jump in
 (arXiv:2610.26466v1, `lem:capacity-time-slice`). -/
def earlierJumpBall {n : ℕ} (x₀ : Space n) (r : ℝ) : Set (Space n) :=
  HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) r

local instance instEarlierLargerSliceDecidableCarrierMem {n : ℕ} (D : GeneralReference.ReferenceDomain n) :
    DecidablePred (fun x : Space n => x ∈ D.carrier) :=
  fun _ => Classical.propDecidable _

local instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The fixed earlier paste for 
(arXiv:2610.26466v1, `lem:capacity-time-slice`). Its local weak supersolutions and initial
traces are the ones for the actual canonical pasted representative. -/
structure EarlierLargerJumpData {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) (x₀ : Space n) (ρ ε τ : ℝ) where
  old : Space n × ℝ → ℝ
  old_matches_obstacle : ∀ z : GeneralReference.continuation D b,
    old z.val = GeneralReference.obstaclePotential hn p hp D b ψ z
  old_continuous : ContinuousOn old (GeneralReference.continuation D b)
  raised : FunctionSpaces.ValueLp D.carrier
  raised_eq : (raised : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
    (fun x => if _hx : x ∈ D.carrier then
      let vT := old (x,T - τ)
      vT + (a - vT) * (earlierJumpBall x₀ (ρ + ε)).indicator (fun _ => (1 : ℝ)) x
      else 0)
  future : Space n × ℝ → ℝ
  future_sections : ∀ t : ℝ, (ht : T - τ < t) →
    (fun x => future (x,t)) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
      _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D (T - τ)
        ⟨t - (T - τ), sub_nonneg.mpr (le_of_lt ht)⟩ raised
  value : Space n × ℝ → ℝ
  value_eq : ∀ z, value z = if T - τ < z.2 then future z else old z
  obstacle_le_value : ∀ z ∈ GeneralReference.continuation D b,
    ψ.function z ≤ value z
  superparabolic : IsSuperparabolic p (D.carrier ×ˢ Ioi b) (fun z => (value z : EReal))
  old_le_value : ∀ z ∈ D.carrier ×ˢ Ioi b, old z ≤ value z
  bounds : ∀ z ∈ D.carrier ×ˢ Ioi b, 0 ≤ value z ∧ value z ≤ a
  local_weak : ∀ x ∈ earlierJumpBall x₀ ρ,
    IsWeakSupersolution p
      (FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) T) value
  local_bounds : ∀ x ∈ earlierJumpBall x₀ ρ,
    ∀ᵐ z ∂volume.restrict
      (FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) T),
      0 ≤ value z ∧ value z ≤ a
  local_trace : ∀ x ∈ earlierJumpBall x₀ ρ,
    HasInitialTraceAtLeast x (ε / 2) a (T - τ) T value

/-- A compactly contained larger Euclidean ball exists for all sufficiently
small positive radius increments. This also covers nonpositive base radii. -/
private theorem earlier_jump_exists_larger_ball {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (x₀ : Space n) (ρ : ℝ)
    (hF : earlierJumpBall x₀ ρ ⊆ D.carrier) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsCompact (earlierJumpBall x₀ (ρ + ε)) ∧
      earlierJumpBall x₀ (ρ + ε) ⊆ D.carrier ∧
      earlierJumpBall x₀ ρ ⊆ earlierJumpBall x₀ (ρ + ε) := by
  by_cases hρ : ρ < 0
  · refine ⟨-ρ, neg_pos.mpr hρ, ?_⟩
    intro ε hε hε₀
    have hR : ρ + ε < 0 := by linarith
    have hbase : Metric.closedBall (HilbertVec.ofVec x₀) ρ = ∅ := by
      ext y
      simp only [Metric.mem_closedBall, Set.mem_empty_iff_false]
      constructor
      · intro hy
        exact (not_le_of_gt hρ) (le_trans dist_nonneg hy)
      · intro h
        exact h.elim
    have hlarge : Metric.closedBall (HilbertVec.ofVec x₀) (ρ + ε) = ∅ := by
      ext y
      simp only [Metric.mem_closedBall, Set.mem_empty_iff_false]
      constructor
      · intro hy
        exact (not_le_of_gt hR) (le_trans dist_nonneg hy)
      · intro h
        exact h.elim
    have hF : earlierJumpBall x₀ ρ = ∅ := by simp [earlierJumpBall, hbase]
    have hFε : earlierJumpBall x₀ (ρ + ε) = ∅ := by
      simp [earlierJumpBall, hlarge]
    refine ⟨by simp [hFε], ?_, ?_⟩
    · simp [hFε]
    · simp [hF, hFε]
  · have hρ0 : 0 ≤ ρ := le_of_not_gt hρ
    let c₀ : HilbertVec n := HilbertVec.ofVec x₀
    let K : Set (HilbertVec n) := Metric.closedBall c₀ ρ
    let D₀ : Set (HilbertVec n) := (HilbertVec.continuousLinearEquivVec n) ⁻¹' D.carrier
    have hD₀ : IsOpen D₀ := D.geometry.1.preimage
      (HilbertVec.continuousLinearEquivVec n).continuous
    have hK : IsCompact K := isCompact_closedBall c₀ ρ
    have hKD : K ⊆ D₀ := by
      intro y hy
      change HilbertVec.toVec y ∈ D.carrier
      exact hF ⟨y, hy, rfl⟩
    obtain ⟨δ, hδ, hδD⟩ := hK.exists_cthickening_subset_open hD₀ hKD
    have hthick : Metric.cthickening δ K = Metric.closedBall c₀ (δ + ρ) := by
      dsimp [K]
      exact cthickening_closedBall (le_of_lt hδ) hρ0 c₀
    refine ⟨δ / 2, by positivity, ?_⟩
    intro ε hε hε₀
    have hεδ : ε ≤ δ := by linarith
    have hlargeSubset : Metric.closedBall c₀ (ρ + ε) ⊆ Metric.closedBall c₀ (δ + ρ) := by
      intro y hy
      apply Metric.mem_closedBall.mpr
      have hy' := Metric.mem_closedBall.mp hy
      linarith
    have hFεD : earlierJumpBall x₀ (ρ + ε) ⊆ D.carrier := by
      rintro y ⟨z, hz, rfl⟩
      have hz' : z ∈ Metric.cthickening δ K := by
        rw [hthick]
        exact hlargeSubset hz
      have hzD := hδD hz'
      change HilbertVec.toVec z ∈ D.carrier at hzD
      exact hzD
    have hFcompact : IsCompact (earlierJumpBall x₀ (ρ + ε)) :=
      (isCompact_closedBall c₀ (ρ + ε)).image
        (HilbertVec.continuousLinearEquivVec n).continuous
    have hFsubset : earlierJumpBall x₀ ρ ⊆ earlierJumpBall x₀ (ρ + ε) := by
      rintro y ⟨z, hz, rfl⟩
      exact ⟨z, Metric.mem_closedBall.mpr (by
        have hz' := Metric.mem_closedBall.mp hz
        linarith), rfl⟩
    exact ⟨hFcompact, hFεD, hFsubset⟩

/-- Compact support of the old obstacle leaves a positive time margin before
`T`; the chosen shift can be made smaller than this margin. -/
private theorem earlier_jump_exists_support_margin {n : ℕ}
    {D : GeneralReference.ReferenceDomain n} {b : ℝ}
    (ψ : GeneralReference.ObstacleDatum D b) (T : ℝ)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ tsupport ψ.function, z.2 < T - δ := by
  let K : Set ℝ := Prod.snd '' tsupport ψ.function
  have hKcompact : IsCompact (tsupport ψ.function) := ψ.compactSupport
  have hK : IsCompact K := hKcompact.image continuous_snd
  by_cases hKn : K.Nonempty
  · obtain ⟨t, ht, hmax⟩ := hK.exists_isMaxOn hKn continuousOn_id
    have htT : t < T := by
      rcases ht with ⟨z, hz, rfl⟩
      exact hψT z hz
    refine ⟨(T - t) / 2, by linarith, ?_⟩
    intro z hz
    have hzK : z.2 ∈ K := ⟨z, hz, rfl⟩
    have hle : z.2 ≤ t := hmax hzK
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro z hz
    have hzK : z.2 ∈ K := ⟨z, hz, rfl⟩
    exact (hKn ⟨z.2, hzK⟩).elim

private theorem earlier_jump_local_trace {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (x : Space n) (R a s S : ℝ)
    (g : FunctionSpaces.ValueLp D.carrier) (q old value : Space n × ℝ → ℝ)
    (hballD : ∀ r : ℝ, 0 < r → r < R →
      FunctionSpaces.quantitativePhysicalBall x r ⊆ D.carrier)
    (hbottom : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ y ∂volume.restrict (FunctionSpaces.quantitativePhysicalBall x r), a ≤ g y)
    (hvalue : ∀ z, value z = if s < z.2 then q z else old z)
    (hsections : ∀ t : ℝ, (ht : s < t) →
      (fun y => q (y,t)) =ᵐ[FunctionSpaces.spatialMeasure D.carrier]
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s ⟨t - s, sub_nonneg.mpr (le_of_lt ht)⟩ g) :
    HasInitialTraceAtLeast x R a s S value := by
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
      _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s (σ t) g
    have hσ : Continuous σ := by fun_prop
    have hL : Continuous L := (_root_.PParabolic.Equation.Evolution.continuous_homogeneousSemigroup hn p hp D s g).comp hσ
    have hLAt : ContinuousAt L s := hL.continuousAt
    have hLs : L s = g := by
      simp [L, σ, _root_.PParabolic.Equation.Evolution.homogeneousSemigroup_zero]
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
    have hvalueSection :
        (fun y => value (y,t)) =ᵐ[ν] (L t : Space n → ℝ) := by
      filter_upwards [hlocalSection] with y hy
      rw [hvalue (y,t), if_pos hst, hy]
    have hdiffSection :
        (fun y => value (y,t) - g y) =ᵐ[ν]
          (fun y => (L t : Space n → ℝ) y - g y) :=
      hvalueSection.sub EventuallyEq.rfl
    exact (eLpNorm_congr_ae hdiffSection).symm


theorem singular_inner_ball_subset {n : ℕ}
    (x₀ x : Space n) (ρ ε r : ℝ) (hε : 0 < ε) (hrpos : 0 < r)
    (hx : x ∈ earlierJumpBall x₀ ρ) (hr : r ≤ ε / 2) :
    FunctionSpaces.quantitativePhysicalBall x r ⊆
      earlierJumpBall x₀ (ρ + ε) := by
  intro y hy
  have hxρ : dist (HilbertVec.ofVec x) (HilbertVec.ofVec x₀) ≤ ρ := by
    rcases hx with ⟨z, hz, rfl⟩
    simpa using (Metric.mem_closedBall.mp hz)
  have hyx : dist (HilbertVec.ofVec y) (HilbertVec.ofVec x) < r := by
    rw [_root_.PParabolic.Analysis.dist_ofVec_eq_spatialLength]
    exact hy
  have hy₀ : dist (HilbertVec.ofVec y) (HilbertVec.ofVec x₀) ≤ ρ + ε := by
    have htriangle := dist_triangle (HilbertVec.ofVec y) (HilbertVec.ofVec x)
      (HilbertVec.ofVec x₀)
    have hrε : r < ε := lt_of_le_of_lt hr
      (div_lt_self hε (by norm_num : 1 < (2 : ℝ)))
    linarith
  exact ⟨HilbertVec.ofVec y, Metric.mem_closedBall.mpr hy₀, by simp⟩

/-- Assemble the canonical earlier/larger paste and its local trace data for
the selected horizon and spatial slice. -/

private theorem earlier_jump_construct {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (ha : 0 ≤ a) (ψ : GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (x₀ : Space n) (ρ ε τ : ℝ)
    (hFε : earlierJumpBall x₀ (ρ + ε) ⊆ D.carrier)
    (hε : 0 < ε) (hτeps : 0 < τ) (hτsupport : ∃ δ > 0,
      (∀ z ∈ tsupport ψ.function, z.2 < T - δ) ∧ τ < δ)
    (hτbottom : τ < T - b) :
    Nonempty (EarlierLargerJumpData hn p hp D b T a ψ x₀ ρ ε τ) := by
  rcases hτsupport with ⟨δ, hδ, hmargin, hτδ⟩
  have hsB : b < T - τ := by linarith
  have hsT : T - τ < T := by linarith
  have hψs : ∀ z ∈ tsupport ψ.function, z.2 < T - τ := by
    intro z hz
    have hzT := hmargin z hz
    linarith
  obtain ⟨v, f, g, hmatch, hvcont, hzero, hweakOld, hvbounds, hsuperOld,
      hOff, hf, hgFormula, hfgBounds, hboundary, hsemInitial, hsemCont,
      hsemContraction, hsemLaw,
      Sg, Vg, Kg, Qg, hSgT, hSgcont, hSgray, hVgmeas, hVgloc, hVgcoh,
      hQgmem, hQgval, hQggrad, hVgfinite, hVgbounds, hKgmem, hKgenergy,
      hWzero,
      q, hq, hqV, hqBounds, hqSections,
      G0, hG0coh, hG0finite,
      Ureal, hUeq, hUsuper, hUae, hUzero, hUbounds, hUlim, hUforc⟩ :=
    _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.canonical_glue hn p hp D b (T - τ) a hsB ha ψ hψcont hψa hψs x₀
      (ρ + ε) hFε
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
  have hOldObstacle (z : Space n × ℝ) (hz : z ∈ GeneralReference.continuation D b) :
      ψ.function z ≤ v z := by
    have hle : (ψ.function z : EReal) ≤ (v z : EReal) := by
      calc
        (ψ.function z : EReal) ≤ GeneralReference.balayage p D b ψ ⟨z, hz⟩ :=
          hψbal ⟨z, hz⟩
        _ = (v z : EReal) := (hOldBal ⟨z, hz⟩).symm
    exact_mod_cast hle
  have hfutureWeak : IsWeakSupersolution p (D.carrier ×ˢ Ioo b T) Ureal := by
    rcases hUforc T hsT with ⟨_, _, _, _, _, _, hweak, _⟩
    exact hweak
  have hballFε (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ)
      (r : ℝ) (hr : 0 < r) (hrε : r ≤ ε / 2) :
      FunctionSpaces.quantitativePhysicalBall x r ⊆
        earlierJumpBall x₀ (ρ + ε) :=
    singular_inner_ball_subset x₀ x ρ ε r hε hr hx hrε
  have hballD (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ)
      (r : ℝ) (hr : 0 < r) (hrε : r ≤ ε / 2) :
      FunctionSpaces.quantitativePhysicalBall x r ⊆ D.carrier :=
    (hballFε x hx r hr hrε).trans hFε
  have hbottom (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ)
      (r : ℝ) (hr : 0 < r) (hrε : r < ε / 2) :
      ∀ᵐ y ∂volume.restrict (FunctionSpaces.quantitativePhysicalBall x r), a ≤ g y := by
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
    have hyFε : y ∈ HilbertVec.toVec '' Metric.closedBall (HilbertVec.ofVec x₀) (ρ + ε) :=
      hballFε x hx r hr hrε.le hyB
    have hyRaised : g y = a := by
      rw [hyFormula]
      simp only [dif_pos hyD]
      rw [Set.indicator_of_mem hyFε]
      ring
    simp [hyRaised]
  have hlocalWeak (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ) :
      IsWeakSupersolution p
        (FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) T) Ureal := by
    let V := FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) T
    let U := D.carrier ×ˢ Ioo b T
    have hVopen : IsOpen V :=
      (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x (ε / 2)).prod isOpen_Ioo
    have hUopen : IsOpen U := D.geometry.1.prod isOpen_Ioo
    have hVU : V ⊆ U := by
      rintro ⟨y,t⟩ ⟨hy, hs, ht⟩
      have hyD := hballD x hx (ε / 2) (by positivity) le_rfl hy
      exact ⟨hyD, ⟨by linarith, ht⟩⟩
    exact IsWeakSupersolution.restrict_open p U V hUopen hVopen hVU Ureal hfutureWeak
  have hlocalBounds (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ) :
      ∀ᵐ z ∂volume.restrict
        (FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) T),
        0 ≤ Ureal z ∧ Ureal z ≤ a := by
    let V := FunctionSpaces.quantitativePhysicalBall x (ε / 2) ×ˢ Ioo (T - τ) T
    have hVopen : IsOpen V :=
      (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x (ε / 2)).prod isOpen_Ioo
    filter_upwards [ae_restrict_mem hVopen.measurableSet] with z hz
    have hzD := hballD x hx (ε / 2) (by positivity) le_rfl hz.1
    have hzt : b < z.2 := by rcases hz.2 with ⟨hst, _⟩; linarith
    have hbounds := hUbounds z ⟨hzD, hzt⟩
    exact ⟨le_trans hbounds.1 hbounds.2.1, hbounds.2.2⟩
  have hlocalTrace (x : Space n) (hx : x ∈ earlierJumpBall x₀ ρ) :
      HasInitialTraceAtLeast x (ε / 2) a (T - τ) T Ureal := by
    have hballD' : ∀ r : ℝ, 0 < r → r < ε / 2 →
        FunctionSpaces.quantitativePhysicalBall x r ⊆ D.carrier :=
      fun r hr hrε => hballD x hx r hr hrε.le
    exact earlier_jump_local_trace hn p hp D x (ε / 2) a (T - τ) T g q v Ureal
      hballD' (hbottom x hx) (fun z => congrFun hUeq z) (fun t ht => hqSections t ht)
  refine ⟨⟨?old, ?oldmatch, ?oldcont, g, ?raisedEq, q, ?sections,
    Ureal, ?valueEq, ?obstacle, ?super, ?oldle, ?bounds, ?localWeak, ?localBounds, ?trace⟩⟩
  · exact v
  · exact hmatch
  · exact hvcont
  · exact hgFormula
  · intro t ht
    exact hqSections t ht
  · intro z
    exact congrFun hUeq z
  · intro z hz
    exact le_trans (hOldObstacle z (by simpa [GeneralReference.continuation] using hz))
      (hUbounds z (by simpa [GeneralReference.continuation] using hz)).2.1
  · exact hUsuper
  · intro z hz
    exact (hUbounds z hz).2.1
  · intro z hz
    exact ⟨le_trans (hUbounds z hz).1 (hUbounds z hz).2.1, (hUbounds z hz).2.2⟩
  · exact hlocalWeak
  · exact hlocalBounds
  · exact hlocalTrace

/-- For every sufficiently small positive radius increment, choose a compactly contained larger ball. Choose the positive seam shift below any prescribed positive cap and below the radius increment. The canonical paste uses the same semigroup family and has the local weak and initial-trace data required on every translated half-radius ball. (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem earlier_larger_jump {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : Space n) (ρ : ℝ)
    (hF : earlierJumpBall x₀ ρ ⊆ D.carrier) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      IsCompact (earlierJumpBall x₀ (ρ + ε)) ∧
      earlierJumpBall x₀ (ρ + ε) ⊆ D.carrier ∧
      ∀ η : ℝ, 0 < η →
        ∃ τ : ℝ, 0 < τ ∧ τ < η ∧ τ < ε ∧ τ < T - b ∧
          (∀ z ∈ tsupport ψ.function, z.2 < T - τ) ∧
          Nonempty (EarlierLargerJumpData hn p hp D b T a ψ x₀ ρ ε τ) := by
  obtain ⟨ε₀, hε₀, hgeometry⟩ := earlier_jump_exists_larger_ball D x₀ ρ hF
  obtain ⟨δ, hδ, hmargin⟩ := earlier_jump_exists_support_margin ψ T hψT
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hε₀'
  obtain ⟨hcompact, hFε, _hFsubset⟩ := hgeometry ε hε hε₀'
  have hTb : 0 < T - b := by linarith
  let m : ℝ := min ε (min δ (T - b))
  have hm : 0 < m := by dsimp [m]; exact lt_min hε (lt_min hδ hTb)
  have hmε : m ≤ ε := by dsimp [m]; exact min_le_left _ _
  have hmδ : m ≤ δ := by
    dsimp [m]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmTb : m ≤ T - b := by
    dsimp [m]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hcompact, hFε, ?_⟩
  intro η hη
  let τ : ℝ := min η m / 2
  have hmin : 0 < min η m := lt_min hη hm
  have hτ : 0 < τ := by dsimp [τ]; exact div_pos hmin (by norm_num)
  have hτhalf : τ < min η m := by
    dsimp [τ]
    exact div_lt_self hmin (by norm_num : 1 < (2 : ℝ))
  have hminη : min η m ≤ η := min_le_left _ _
  have hminm : min η m ≤ m := min_le_right _ _
  have hτm : τ < m := hτhalf.trans_le hminm
  have hτε : τ < ε := hτm.trans_le hmε
  have hτδ : τ < δ := hτm.trans_le hmδ
  have hτbottom : τ < T - b := hτm.trans_le hmTb
  have hτη : τ < η := hτhalf.trans_le hminη
  have hψshift : ∀ z ∈ tsupport ψ.function, z.2 < T - τ := by
    intro z hz
    have hzT := hmargin z hz
    linarith
  have hdata := earlier_jump_construct hn p hp D b T a ha ψ hψcont hψa
    x₀ ρ ε τ hFε hε hτ ⟨δ, hδ, hmargin, hτδ⟩ hτbottom
  exact ⟨τ, hτ, hτη, hτε, hτbottom, hψshift, hdata⟩


end PParabolic.Internal.TierC.CapacityAddedTimeSlice
