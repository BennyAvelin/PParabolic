/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CompactObstacle
public import PParabolic.GeneralReference.ContinuationPotential
public import PParabolic.GeneralReference.ObstaclePotential
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization
import PParabolic.GeneralReference.Continuation.ContinuationPotentialCharacterization
import PParabolic.Capacity.ReductionAndPenaltyConvergence
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.Analysis.Geometry.ComparisonTopology

/-! Proof-specific outer-potential limits for capacity added-time slices. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

/-! The two original obstacles and their pointwise maximum. -/

/-- The retained obstacle, the added obstacle, and their pointwise maximum. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
inductive OuterPotentialFamily where
  | retained
  | added
  | union

/-- The compact set associated with one member of `OuterPotentialFamily`. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
def outerPotentialSet {n : ℕ} (K F : Set (Space n × ℝ)) :
    OuterPotentialFamily → Set (Space n × ℝ)
  | .retained => K
  | .added => F
  | .union => K ∪ F

/-- The paired continuous obstacle used for one family. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
def outerPotentialFunction {n : ℕ}
    (ψ φ ξ : ℕ → Space n × ℝ → ℝ) :
    OuterPotentialFamily → ℕ → Space n × ℝ → ℝ
  | .retained, j => ψ j
  | .added, j => φ j
  | .union, j => ξ j

/-- The compact collar used for one family. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
def outerPotentialCollar {n : ℕ}
    (K_m F_m L_m : ℕ → Set (Space n × ℝ)) :
    OuterPotentialFamily → ℕ → Set (Space n × ℝ)
  | .retained, j => K_m j
  | .added, j => F_m j
  | .union, j => L_m j

/-- Replace only the compact set in a capacity datum, retaining its reference cylinder and height. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
def capacityDatumOnCompact {n : ℕ}
    (d : GeneralReference.CapacityDatum n) (K : Set (Space n × ℝ))
    (hK : IsCompact K) (hKQ : K ⊆ GeneralReference.cylinder d.toReferenceCylinder) :
    GeneralReference.CapacityDatum n :=
  { toReferenceCylinder := d.toReferenceCylinder
    height := d.height
    compactSet := K
    height_pos := d.height_pos
    isCompact := hK
    subset := hKQ }

/-- Fixed geometric data for the potential-limit argument. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
structure OuterObstacleData {n : ℕ}
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (K U : Set (Space n × ℝ)) (a : ℝ) where
  obstacle : ℕ → Space n × ℝ → ℝ
  collars : ℕ → Set (Space n × ℝ)
  support : Set (Space n × ℝ)
  support_compact : IsCompact support
  support_subset : support ⊆ U
  support_continuation : support ⊆ GeneralReference.continuation D b
  properties : ∀ m, Continuous (obstacle m) ∧ HasCompactSupport (obstacle m) ∧
    tsupport (obstacle m) ⊆ support ∧ collars m = tsupport (obstacle m) ∧
    IsCompact (collars m) ∧ K ⊆ interior (collars m) ∧
    ∀ z, 0 ≤ obstacle m z ∧ obstacle m z ≤ a
  nested : ∀ m, collars (m + 1) ⊆ interior (collars m)
  intersection : (⋂ m, collars m) = K
  sandwich : ∀ m z,
    a * Set.indicator (collars (m + 1)) (fun _ => (1 : ℝ)) z ≤ obstacle m z ∧
      obstacle m z ≤ a * Set.indicator (collars m) (fun _ => (1 : ℝ)) z
  antitone : ∀ z, Antitone (fun m => obstacle m z)
  eventually_subset_open : ∀ O : Set (Space n × ℝ), IsOpen O → K ⊆ O →
    ∀ᶠ m in atTop, collars m ⊆ O
  pointwise_limit : ∀ z, Tendsto (fun m => obstacle m z) atTop
    (𝓝 (a * Set.indicator K (fun _ => (1 : ℝ)) z))

private theorem raw_outer_infimum {n : ℕ} {p : Exponent}
    (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (K : Set (Space n × ℝ)) (a : ℝ) (ha : 0 < a)
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψplateau : ∀ j z, z ∈ K → ψ j z = a)
    (hψanti : ∀ z, Antitone (fun j => ψ j z))
    (hnear : ∀ O : Set (Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O)
    (hKU : K ⊆ U) :
    (∀ z ∈ U, Antitone (fun j =>
      Supersolutions.Comparison.pointwiseReduction p U (ψ j) z)) ∧
    (∀ z ∈ U,
      (⨅ j, Supersolutions.Comparison.pointwiseReduction p U (ψ j) z) =
        Supersolutions.Comparison.pointwiseReduction p U
          (K.indicator (fun _ => a)) z) := by
  classical
  let ψK : Space n × ℝ → ℝ := K.indicator (fun _ => a)
  let R : ℕ → Space n × ℝ → EReal :=
    fun j z => Supersolutions.Comparison.pointwiseReduction p U (ψ j) z
  have hKle (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) : ψK z ≤ ψ j z := by
    by_cases hzK : z ∈ K
    · have hval := hψplateau j z hzK
      simp only [ψK, Set.indicator_of_mem hzK]
      exact le_of_eq hval.symm
    · have hnonneg := hψbounds j z
      simp only [ψK, Set.indicator_of_notMem hzK]
      exact hnonneg.1
  have hRawLower (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      Supersolutions.Comparison.pointwiseReduction p U ψK z ≤ R j z := by
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U ψK, v.val z) ≤ _
    apply le_iInf
    intro v
    have hvK : v.val ∈ Supersolutions.Comparison.pointwiseMajorants p U ψK := by
      refine ⟨v.property.1, ?_⟩
      intro y hy
      exact ⟨(v.property.2 y hy).1,
        (EReal.coe_le_coe_iff.mpr (hKle j y hy)).trans (v.property.2 y hy).2⟩
    exact iInf_le_of_le (⟨v.val, hvK⟩ :
      Supersolutions.Comparison.pointwiseMajorants p U ψK) le_rfl
  have hAntitone (z : Space n × ℝ) (hz : z ∈ U) :
      Antitone (fun j => R j z) := by
    intro i j hij
    change (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U (ψ j), v.val z) ≤ _
    apply le_iInf
    intro v
    have hvj : v.val ∈ Supersolutions.Comparison.pointwiseMajorants p U (ψ j) := by
      refine ⟨v.property.1, ?_⟩
      intro y hy
      exact ⟨(v.property.2 y hy).1,
        (EReal.coe_le_coe_iff.mpr (hψanti y hij)).trans (v.property.2 y hy).2⟩
    exact iInf_le_of_le (⟨v.val, hvj⟩ :
      Supersolutions.Comparison.pointwiseMajorants p U (ψ j)) le_rfl
  have hRawNonneg (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) : 0 ≤ R j z := by
    change 0 ≤ ⨅ v : Supersolutions.Comparison.pointwiseMajorants p U (ψ j), v.val z
    apply le_iInf
    intro v
    exact (v.property.2 z hz).1
  have hWleShift (v : Supersolutions.Comparison.pointwiseMajorants p U ψK)
      (δ : ℝ) (hδ : 0 < δ) (z : Space n × ℝ) (hz : z ∈ U) :
      (⨅ j, R j z) ≤ v.val z + (δ : EReal) := by
    let O : Set (Space n × ℝ) :=
      U ∩ {y | ((a - δ : ℝ) : EReal) < v.val y}
    have hO : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hstrict :
          {x | ((a - δ : ℝ) : EReal) < v.val x} ∈ 𝓝[U] y :=
        (lowerSemicontinuousWithinAt_iff.mp (v.property.1.1 y hy.1))
          ((a - δ : ℝ) : EReal) hy.2
      rw [hU.nhdsWithin_eq hy.1] at hstrict
      filter_upwards [hstrict, hU.mem_nhds hy.1] with x hxlt hxU
      exact ⟨hxU, hxlt⟩
    have hKO : K ⊆ O := by
      intro y hyK
      have hyU := hKU hyK
      have hvK : (a : EReal) ≤ v.val y := by
        simpa [ψK, hyK] using (v.property.2 y hyU).2
      exact ⟨hyU, (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hvK⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hnear O hO hKO)
    have hshiftSuper : IsSuperparabolic p U
        (fun y => min (v.val y) (a : EReal) + (δ : EReal)) :=
      PParabolic.IsSuperparabolic.min_const_add_const hU (le_of_lt ha) v.val v.property.1
        (fun y hy => (v.property.2 y hy).1)
    have hshiftObstacle (j : ℕ) (hj : N ≤ j) (y : Space n × ℝ) (hy : y ∈ U) :
        (ψ j y : EReal) ≤ min (v.val y) (a : EReal) + (δ : EReal) := by
      by_cases hs : y ∈ tsupport (ψ j)
      · have hyO := hN j hj hs
        have hltMin : ((a - δ : ℝ) : EReal) < min (v.val y) (a : EReal) :=
          lt_min hyO.2 (EReal.coe_lt_coe_iff.mpr (by linarith))
        have hminBounds :
            0 ≤ min (v.val y) (a : EReal) ∧
              min (v.val y) (a : EReal) ≤ (a : EReal) :=
          ⟨le_min (v.property.2 y hy).1
              (EReal.coe_le_coe_iff.mpr (le_of_lt ha)),
            min_le_right _ _⟩
        have hminCoe :
            ((min (v.val y) (a : EReal)).toReal : EReal) =
              min (v.val y) (a : EReal) :=
          EReal.coe_toReal
            (ne_top_of_le_ne_top (EReal.coe_ne_top a) hminBounds.2)
            (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hminBounds.1))
        have hltReal : a - δ < (min (v.val y) (a : EReal)).toReal := by
          apply EReal.coe_lt_coe_iff.mp
          rw [hminCoe]
          exact hltMin
        have hsum :
            min (v.val y) (a : EReal) + (δ : EReal) =
              (((min (v.val y) (a : EReal)).toReal + δ : ℝ) : EReal) := by
          rw [EReal.coe_add, hminCoe]
        rw [hsum]
        exact EReal.coe_le_coe_iff.mpr
          (by linarith [((hψbounds j y).2)])
      · have hzero : ψ j y = 0 := image_eq_zero_of_notMem_tsupport hs
        rw [hzero]
        exact add_nonneg (le_min (v.property.2 y hy).1
          (EReal.coe_le_coe_iff.mpr (le_of_lt ha)))
          (EReal.coe_le_coe_iff.mpr hδ.le)
    have hshiftMajorant (j : ℕ) (hj : N ≤ j) :
        (fun y => min (v.val y) (a : EReal) + (δ : EReal)) ∈
          Supersolutions.Comparison.pointwiseMajorants p U (ψ j) := by
      refine ⟨hshiftSuper, ?_⟩
      intro y hy
      refine ⟨add_nonneg
        (le_min (v.property.2 y hy).1
          (EReal.coe_le_coe_iff.mpr (le_of_lt ha)))
        (EReal.coe_le_coe_iff.mpr hδ.le), hshiftObstacle j hj y hy⟩
    have hshiftRed (j : ℕ) (hj : N ≤ j) :
        R j z ≤ min (v.val z) (a : EReal) + (δ : EReal) := by
      change (⨅ w : Supersolutions.Comparison.pointwiseMajorants p U (ψ j), w.val z) ≤ _
      exact iInf_le_of_le ⟨_, hshiftMajorant j hj⟩ le_rfl
    exact (iInf_le (fun j => R j z) N).trans
      ((hshiftRed N le_rfl).trans (add_le_add_left (min_le_left _ _) _))
  have hInfLeRaw (z : Space n × ℝ) (hz : z ∈ U) :
      (⨅ j, R j z) ≤
        Supersolutions.Comparison.pointwiseReduction p U ψK z := by
    change (⨅ j, R j z) ≤
      (⨅ v : Supersolutions.Comparison.pointwiseMajorants p U ψK, v.val z)
    apply le_iInf
    intro v
    apply le_of_not_gt
    intro hgt
    have htop : v.val z ≠ ⊤ := by
      intro heq
      have hfalse : (⊤ : EReal) < ⨅ j, R j z := by
        rw [← heq]
        exact hgt
      exact (not_lt_of_ge le_top) hfalse
    have hbot : v.val z ≠ ⊥ := v.property.1.2.1 z hz
    have hvcast : ((v.val z).toReal : EReal) = v.val z :=
      EReal.coe_toReal htop hbot
    obtain ⟨c, hvc, hcW⟩ := EReal.exists_between_coe_real hgt
    have hvcReal : (v.val z).toReal < c := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hvcast]
      exact hvc
    let δ : ℝ := (c - (v.val z).toReal) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hshift := hWleShift v δ hδ z hz
    have hsum : v.val z + (δ : EReal) = ((v.val z).toReal + δ : ℝ) := by
      rw [EReal.coe_add, hvcast]
    have hsmall : v.val z + (δ : EReal) < (c : EReal) := by
      rw [hsum]
      apply EReal.coe_lt_coe_iff.mpr
      dsimp [δ]
      linarith
    exact (not_lt_of_ge (hshift.trans hsmall.le)) hcW
  have hRawEq (z : Space n × ℝ) (hz : z ∈ U) :
      (⨅ j, R j z) =
        Supersolutions.Comparison.pointwiseReduction p U ψK z := by
    apply le_antisymm (hInfLeRaw z hz)
    apply le_iInf
    intro j
    exact hRawLower j z hz
  refine ⟨?_, hRawEq⟩
  intro z hz
  exact hAntitone z hz

private theorem balayage_ae_limit {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (K : Set (Space n × ℝ))
    (hKU : K ⊆ GeneralReference.continuation D b)
    (a : ℝ) (ha : 0 < a)
    (ψ : ℕ → Space n × ℝ → ℝ)
    (hψbounds : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψplateau : ∀ j z, z ∈ K → ψ j z = a)
    (hψanti : ∀ z, Antitone (fun j => ψ j z))
    (hnear : ∀ O : Set (Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O)
    (obstacles : ℕ → GeneralReference.ObstacleDatum D b)
    (hobstacle : ∀ j, (obstacles j).function = ψ j)
    (limitObstacle : GeneralReference.ObstacleDatum D b)
    (hlimitObstacle : limitObstacle.function = K.indicator (fun _ => a))
    (uLimit : Space n × ℝ → ℝ)
    (huLimit : ∀ z : GeneralReference.continuation D b,
      (uLimit z.val : EReal) = GeneralReference.balayage p D b limitObstacle z) :
    ∃ (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n),
      (∀ j, IsWeakSupersolutionWith p (GeneralReference.continuation D b) (u j) (G j)) ∧
      (∀ j, ∀ z : GeneralReference.continuation D b,
        (u j z.val : EReal) = GeneralReference.balayage p D b (obstacles j) z) ∧
      (∀ j, (fun z : GeneralReference.continuation D b => u j z.val) =
        GeneralReference.obstaclePotential hn p hp D b (obstacles j)) ∧
      (∀ z, z ∈ GeneralReference.continuation D b →
        Antitone (fun j => u j z)) ∧
      (∀ z, z ∈ GeneralReference.continuation D b →
        Analysis.Comparison.lowerRegularization (GeneralReference.continuation D b)
          (fun y => ⨅ j, (u j y : EReal)) z = (uLimit z : EReal)) ∧
      ∀ᵐ z ∂volume.restrict (GeneralReference.continuation D b),
        Tendsto (fun j => (u j z : EReal)) atTop
          (𝓝 (uLimit z : EReal)) := by
  classical
  let U := GeneralReference.continuation D b
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hRaw := raw_outer_infimum (p := p) U hU K a ha ψ hψbounds
    hψplateau hψanti hnear hKU
  have hRawAnti := hRaw.1
  have hRawEq := hRaw.2
  have hψboundsU (j : ℕ) (z : Space n × ℝ) (_hz : z ∈ U) :
      0 ≤ ψ j z ∧ ψ j z ≤ a := hψbounds j z
  have hlimitBounds (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ limitObstacle.function z ∧ limitObstacle.function z ≤ a := by
    rw [hlimitObstacle]
    by_cases hzk : z ∈ K <;> simp [hzk, ha.le]
  have hEnv (j : ℕ) :=
    Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source
      hn p hp U hU a ha.le (ψ j) (fun z hz => hψboundsU j z hz)
  have hBridge (j : ℕ) :=
    Obstacle.Internal.Comparison.bounded_reduction_source
      p U hU a ha.le (ψ j) (fun z hz => hψboundsU j z hz)
  have hReg (j : ℕ) :=
    Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
      p U hU a ha.le (ψ j) (fun z hz => hψboundsU j z hz)
  have hEnvLimit :=
    Capacity.Internal.Legacy.Comparison.bounded_reduction_envelope_source
      hn p hp U hU a ha.le limitObstacle.function hlimitBounds
  have hBridgeLimit :=
    Obstacle.Internal.Comparison.bounded_reduction_source
      p U hU a ha.le limitObstacle.function hlimitBounds
  have hRegLimit :=
    Capacity.Internal.Evolution.Penalty.bounded_reduction_envelope_regularization_source
      p U hU a ha.le limitObstacle.function hlimitBounds
  have hsupplier (j : ℕ) :=
    PParabolic.Internal.TierC.balayage_properties hn p hp D b (obstacles j)
  choose u hu _hSuper hWeak _hnonneg _hupper _hzero _hstrip _hP using hsupplier
  have hraw (j : ℕ) : ∃ G : Space n × ℝ → HilbertVec n,
      IsWeakSupersolutionWith p U (u j) G := by
    exact (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hU (u j)).mp (hWeak j)
  choose G hG using hraw
  have hPjEq (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      (u j z : EReal) =
        Analysis.Comparison.lowerRegularization U
          (Supersolutions.Comparison.pointwiseReduction p U (ψ j)) z := by
    have hsource := hu j ⟨z, hz⟩
    simpa only [GeneralReference.balayage, hobstacle j] using hsource
  have hPjAE (j : ℕ) : ∀ᵐ z ∂volume.restrict U,
      (u j z : EReal) = Supersolutions.Comparison.pointwiseReduction p U (ψ j) z := by
    filter_upwards [hEnv j |>.2.1, ae_restrict_mem hU.measurableSet] with z henv hz
    calc
      (u j z : EReal) = Analysis.Comparison.lowerRegularization U
          (Supersolutions.Comparison.pointwiseReduction p U (ψ j)) z := hPjEq j z hz
      _ = boundedBalayage p U (ψ j) a z := (hReg j z hz).symm
      _ = Obstacle.Comparison.boundedPointwiseReduction p U (ψ j) a z := henv
      _ = Supersolutions.Comparison.pointwiseReduction p U (ψ j) z :=
        (hBridge j).2.2.1 z hz
  have hLimitAE : ∀ᵐ z ∂volume.restrict U,
      (uLimit z : EReal) =
        Supersolutions.Comparison.pointwiseReduction p U limitObstacle.function z := by
    filter_upwards [hEnvLimit.2.1, ae_restrict_mem hU.measurableSet] with z henv hz
    calc
      (uLimit z : EReal) = GeneralReference.balayage p D b limitObstacle ⟨z, hz⟩ :=
        huLimit ⟨z, hz⟩
      _ = boundedBalayage p U limitObstacle.function a z := by
        rw [hRegLimit z hz]
        rfl
      _ = Obstacle.Comparison.boundedPointwiseReduction p U limitObstacle.function a z := henv
      _ = Supersolutions.Comparison.pointwiseReduction p U limitObstacle.function z :=
        (hBridgeLimit).2.2.1 z hz
  have hRawNonneg (j : ℕ) (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ Supersolutions.Comparison.pointwiseReduction p U (ψ j) z := by
    change 0 ≤ ⨅ v : Supersolutions.Comparison.pointwiseMajorants p U (ψ j), v.val z
    apply le_iInf
    intro v
    exact (v.property.2 z hz).1
  have hRawTendsto (z : Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => Supersolutions.Comparison.pointwiseReduction p U (ψ j) z)
        atTop (𝓝 (Supersolutions.Comparison.pointwiseReduction p U
          (K.indicator (fun _ => a)) z)) := by
    have hbelow : BddBelow (Set.range fun j =>
        Supersolutions.Comparison.pointwiseReduction p U (ψ j) z) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact hRawNonneg j z hz
    have h := tendsto_atTop_ciInf (hRawAnti z hz) hbelow
    rw [hRawEq z hz] at h
    exact h
  have hPotentialAnti (z : Space n × ℝ) (hz : z ∈ U) :
      Antitone (fun j => u j z) := by
    intro i j hij
    have hreg := PParabolic.Analysis.Comparison.lowerRegularization_mono_on
      U
      (fun y => Supersolutions.Comparison.pointwiseReduction p U (ψ j) y)
      (fun y => Supersolutions.Comparison.pointwiseReduction p U (ψ i) y)
      (fun y hy => hRawAnti y hy hij) z
    have hcoe : (u j z : EReal) ≤ (u i z : EReal) := by
      rw [hPjEq j z hz, hPjEq i z hz]
      exact hreg
    exact EReal.coe_le_coe_iff.mp hcoe
  have hPotentialRegularization (z : Space n × ℝ) (hz : z ∈ U) :
      Analysis.Comparison.lowerRegularization U (fun y => ⨅ j, (u j y : EReal)) z =
        (uLimit z : EReal) := by
    let R : ℕ → Space n × ℝ → EReal := fun j y =>
      Supersolutions.Comparison.pointwiseReduction p U (ψ j) y
    let Rlim : Space n × ℝ → EReal := fun y =>
      Supersolutions.Comparison.pointwiseReduction p U (K.indicator (fun _ => a)) y
    let W : Space n × ℝ → EReal := fun y => ⨅ j, (u j y : EReal)
    have hRawEq' (y : Space n × ℝ) (hy : y ∈ U) : (⨅ j, R j y) = Rlim y := by
      simpa [R, Rlim] using hRawEq y hy
    have hWleRaw (y : Space n × ℝ) (hy : y ∈ U) : W y ≤ Rlim y := by
      rw [← hRawEq' y hy]
      apply le_iInf
      intro j
      calc
        W y ≤ (u j y : EReal) := iInf_le _ j
        _ = Analysis.Comparison.lowerRegularization U (R j) y :=
          hPjEq j y hy
        _ ≤ R j y :=
          (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU
            (R j)).2.1 y hy
    have hRegWleRaw := PParabolic.Analysis.Comparison.lowerRegularization_mono_on
      U W Rlim hWleRaw z
    have hRegRawLeWOn (y : Space n × ℝ) (hy : y ∈ U) :
        Analysis.Comparison.lowerRegularization U Rlim y ≤ W y := by
      apply le_iInf
      intro j
      have hReduceOrder (x : Space n × ℝ) (hx : x ∈ U) : Rlim x ≤ R j x := by
        rw [← hRawEq' x hx]
        exact iInf_le _ j
      have hRegLej := PParabolic.Analysis.Comparison.lowerRegularization_mono_on
        U Rlim (R j) hReduceOrder y
      exact hRegLej.trans (hPjEq j y hy).symm.le
    have hEnvW := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU W
    have hEnvRawLimit :=
      Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU Rlim
    have hRegRawLeRegW : Analysis.Comparison.lowerRegularization U Rlim z ≤
        Analysis.Comparison.lowerRegularization U W z :=
      hEnvW.2.2 (Analysis.Comparison.lowerRegularization U Rlim) hEnvRawLimit.1
        hRegRawLeWOn z hz
    have hRegEq := le_antisymm hRegWleRaw hRegRawLeRegW
    have hCanonical (z : Space n × ℝ) (hz : z ∈ U) :
        (uLimit z : EReal) = Analysis.Comparison.lowerRegularization U Rlim z := by
      simpa only [Rlim, GeneralReference.balayage, hlimitObstacle] using huLimit ⟨z, hz⟩
    exact hRegEq.trans (hCanonical z hz).symm
  have hAEall : ∀ᵐ z ∂volume.restrict U, ∀ j,
      (u j z : EReal) = Supersolutions.Comparison.pointwiseReduction p U (ψ j) z := by
    rw [ae_all_iff]
    intro j
    exact hPjAE j
  have hLimitTarget : ∀ᵐ z ∂volume.restrict U,
      (uLimit z : EReal) = Supersolutions.Comparison.pointwiseReduction p U
        (K.indicator (fun _ => a)) z := by
    simpa only [hlimitObstacle] using hLimitAE
  have hLimit : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => (u j z : EReal)) atTop (𝓝 (uLimit z : EReal)) := by
    filter_upwards [hAEall, hLimitTarget, ae_restrict_mem hU.measurableSet]
      with z hseq htarget hz
    have hseq' : (fun j => (u j z : EReal)) =ᶠ[atTop]
        (fun j => Supersolutions.Comparison.pointwiseReduction p U (ψ j) z) :=
      Filter.Eventually.of_forall hseq
    have h := (hRawTendsto z hz).congr' hseq'.symm
    rw [← htarget] at h
    exact h
  refine ⟨u, G, hG, hu, ?_, ?_, ?_, hLimit⟩
  intro j
  apply (GeneralReference.obstaclePotential_characterization hn p hp D b
    (obstacles j) (fun z => u j z.val)).mp
  exact hu j
  · intro z hz
    exact hPotentialAnti z hz
  · intro z hz
    exact hPotentialRegularization z hz

/-- (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`): for the fixed outer-obstacle sequences of,
the continuous potentials, compact-collar potentials, and their paired maxima
all converge almost everywhere on the same continuation to the canonical
potentials of the corresponding compact sets. -/
theorem outer_potential_limit {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p)
    (d : GeneralReference.CapacityDatum n)
    (F V : Set (Space n × ℝ)) (hF : IsCompact F)
    (_hV : IsOpen V) (hVQ : V ⊆ GeneralReference.cylinder d.toReferenceCylinder)
    (hKV : d.compactSet ⊆ V) (hFV : F ⊆ V)
    (A : OuterObstacleData d.domain d.bottom d.compactSet V d.height)
    (B : OuterObstacleData d.domain d.bottom F V d.height) :
    ∃ (ξ : ℕ → Space n × ℝ → ℝ)
      (L_m : ℕ → Set (Space n × ℝ)) (N : Set (Space n × ℝ)),
      N = A.support ∪ B.support ∧ IsCompact N ∧ N ⊆ V ∧
      N ⊆ GeneralReference.continuation d.domain d.bottom ∧
      (∀ m z, ξ m z = max (A.obstacle m z) (B.obstacle m z)) ∧
      (∀ m, Continuous (ξ m) ∧ HasCompactSupport (ξ m) ∧
        tsupport (ξ m) ⊆ N ∧ ∀ z, 0 ≤ ξ m z ∧ ξ m z ≤ d.height) ∧
      (∀ z, Antitone (fun m => ξ m z)) ∧
      (∀ z, Tendsto (fun m => ξ m z) atTop
        (𝓝 (d.height * Set.indicator (d.compactSet ∪ F) (fun _ => (1 : ℝ)) z))) ∧
      (∀ m, L_m m = A.collars m ∪ B.collars m) ∧
      (∀ m, IsCompact (L_m m) ∧ d.compactSet ∪ F ⊆ interior (L_m m)) ∧
      (∀ m, L_m (m + 1) ⊆ interior (L_m m)) ∧
      (⋂ m, L_m m) = d.compactSet ∪ F ∧
      (∀ O : Set (Space n × ℝ), IsOpen O → d.compactSet ∪ F ⊆ O →
        ∀ᶠ m in atTop, L_m m ⊆ O) ∧
      (∀ m z,
        d.height * Set.indicator (L_m (m + 1)) (fun _ => (1 : ℝ)) z ≤ ξ m z ∧
          ξ m z ≤ d.height * Set.indicator (L_m m) (fun _ => (1 : ℝ)) z) ∧
      ∃ (outerDatum : OuterPotentialFamily → ℕ →
          GeneralReference.ObstacleDatum d.domain d.bottom)
        (collarDatum : OuterPotentialFamily → ℕ →
          GeneralReference.CapacityDatum n)
        (limitDatum : OuterPotentialFamily → GeneralReference.CapacityDatum n)
        (outerValue : OuterPotentialFamily → ℕ → Space n × ℝ → ℝ)
        (outerGradient : OuterPotentialFamily → ℕ →
          Space n × ℝ → HilbertVec n)
        (collarValue : OuterPotentialFamily → ℕ → Space n × ℝ → ℝ)
        (collarGradient : OuterPotentialFamily → ℕ →
          Space n × ℝ → HilbertVec n)
        (limitValue : OuterPotentialFamily → Space n × ℝ → ℝ)
        (limitGradient : OuterPotentialFamily → Space n × ℝ → HilbertVec n),
        (∀ c m, (outerDatum c m).function =
          outerPotentialFunction A.obstacle B.obstacle ξ c m) ∧
        (∀ c m, IsWeakSupersolutionWith p
          (GeneralReference.continuation d.domain d.bottom)
          (outerValue c m) (outerGradient c m)) ∧
        (∀ (c : OuterPotentialFamily) (m : ℕ)
          (z : GeneralReference.continuation d.domain d.bottom),
          (outerValue c m z.val : EReal) =
            GeneralReference.balayage p d.domain d.bottom (outerDatum c m) z) ∧
        (∀ c m, (fun z : GeneralReference.continuation d.domain d.bottom =>
          outerValue c m z.val) = GeneralReference.obstaclePotential hn p hp
            d.domain d.bottom (outerDatum c m)) ∧
        (∀ c m, (collarDatum c m).domain = d.domain ∧
          (collarDatum c m).bottom = d.bottom ∧
          (collarDatum c m).top = d.top ∧
          (collarDatum c m).height = d.height ∧
          (collarDatum c m).compactSet =
            outerPotentialCollar A.collars B.collars L_m c m) ∧
        (∀ c m, IsWeakSupersolutionWith p
          (GeneralReference.continuation d.domain d.bottom)
          (collarValue c m) (collarGradient c m)) ∧
        (∀ (c : OuterPotentialFamily) (m : ℕ)
          (z : GeneralReference.continuation (collarDatum c m).domain
            (collarDatum c m).bottom),
          (collarValue c m z.val : EReal) =
            GeneralReference.balayage p (collarDatum c m).domain
              (collarDatum c m).bottom
              (GeneralReference.compactObstacle (collarDatum c m)) z) ∧
        (∀ c m, (fun z : GeneralReference.continuation (collarDatum c m).domain
          (collarDatum c m).bottom => collarValue c m z.val) =
            GeneralReference.continuationPotential hn p hp (collarDatum c m)) ∧
        (∀ c, (limitDatum c).domain = d.domain ∧
          (limitDatum c).bottom = d.bottom ∧
          (limitDatum c).top = d.top ∧
          (limitDatum c).height = d.height ∧
          (limitDatum c).compactSet = outerPotentialSet d.compactSet F c) ∧
        (∀ c, IsWeakSupersolutionWith p
          (GeneralReference.continuation d.domain d.bottom)
          (limitValue c) (limitGradient c)) ∧
        (∀ (c : OuterPotentialFamily)
          (z : GeneralReference.continuation (limitDatum c).domain (limitDatum c).bottom),
          (limitValue c z.val : EReal) =
            GeneralReference.balayage p (limitDatum c).domain (limitDatum c).bottom
              (GeneralReference.compactObstacle (limitDatum c)) z) ∧
        (∀ c, (fun z : GeneralReference.continuation (limitDatum c).domain
          (limitDatum c).bottom => limitValue c z.val) =
            GeneralReference.continuationPotential hn p hp (limitDatum c)) ∧
        (∀ c z, z ∈ GeneralReference.continuation d.domain d.bottom →
          Antitone (fun m => outerValue c m z)) ∧
        (∀ c z, z ∈ GeneralReference.continuation d.domain d.bottom →
          Antitone (fun m => collarValue c m z)) ∧
        (∀ c z, z ∈ GeneralReference.continuation d.domain d.bottom →
          Analysis.Comparison.lowerRegularization
            (GeneralReference.continuation d.domain d.bottom)
            (fun y => ⨅ m, (outerValue c m y : EReal)) z = (limitValue c z : EReal)) ∧
        (∀ c z, z ∈ GeneralReference.continuation d.domain d.bottom →
          Analysis.Comparison.lowerRegularization
            (GeneralReference.continuation d.domain d.bottom)
            (fun y => ⨅ m, (collarValue c m y : EReal)) z = (limitValue c z : EReal)) ∧
        (∀ c, ∀ᵐ z ∂volume.restrict (GeneralReference.continuation d.domain d.bottom),
          Tendsto (fun m => (outerValue c m z : EReal)) atTop
            (𝓝 (limitValue c z : EReal))) ∧
        ∀ c, ∀ᵐ z ∂volume.restrict (GeneralReference.continuation d.domain d.bottom),
          Tendsto (fun m => (collarValue c m z : EReal)) atTop
            (𝓝 (limitValue c z : EReal)) := by
  classical
  let U := GeneralReference.continuation d.domain d.bottom
  let K := d.compactSet
  let a := d.height
  let familySet := outerPotentialSet K F
  let collarSet := outerPotentialCollar A.collars B.collars
  let outerFunction := outerPotentialFunction A.obstacle B.obstacle
  let N := A.support ∪ B.support
  let ξ : ℕ → Space n × ℝ → ℝ := fun m z => max (A.obstacle m z) (B.obstacle m z)
  let L_m : ℕ → Set (Space n × ℝ) := fun m => A.collars m ∪ B.collars m
  have hNU : N ⊆ V := union_subset A.support_subset B.support_subset
  have hNcompact : IsCompact N := A.support_compact.union B.support_compact
  have hUD : V ⊆ U := by
    intro z hz
    have hzQ := hVQ hz
    change z.1 ∈ d.domain.carrier ∧ d.bottom < z.2
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
    exact ⟨hzQ.1, hzQ.2.1⟩
  have hNU' : N ⊆ U := hNU.trans hUD
  have hξsupport (m : ℕ) : tsupport (ξ m) ⊆ N := by
    have hbin : tsupport (fun z => max (A.obstacle m z) (B.obstacle m z)) ⊆
        tsupport (A.obstacle m) ∪ tsupport (B.obstacle m) := by
      exact tsupport_binop_subset max (max_self 0) _ _
    exact hbin.trans (union_subset
      ((A.properties m).2.2.1.trans subset_union_left)
      ((B.properties m).2.2.1.trans subset_union_right))
  have hξsupportL (m : ℕ) : tsupport (ξ m) ⊆ L_m m := by
    have hbin : tsupport (fun z => max (A.obstacle m z) (B.obstacle m z)) ⊆
        tsupport (A.obstacle m) ∪ tsupport (B.obstacle m) :=
      tsupport_binop_subset max (max_self 0) _ _
    rcases A.properties m with ⟨_, _, _, hAeq, _, _, _⟩
    rcases B.properties m with ⟨_, _, _, hBeq, _, _, _⟩
    have hAsub : tsupport (A.obstacle m) ⊆ A.collars m := hAeq.symm.subset
    have hBsub : tsupport (B.obstacle m) ⊆ B.collars m := hBeq.symm.subset
    exact hbin.trans (union_subset
      (hAsub.trans (show A.collars m ⊆ L_m m from subset_union_left))
      (hBsub.trans (show B.collars m ⊆ L_m m from subset_union_right)))
  have hξcompact (m : ℕ) : HasCompactSupport (ξ m) :=
    hNcompact.of_isClosed_subset (isClosed_tsupport _) (hξsupport m)
  have hξbounds (m : ℕ) (z : Space n × ℝ) :
      0 ≤ ξ m z ∧ ξ m z ≤ a := by
    rcases A.properties m with ⟨_, _, _, _, _, _, hA⟩
    rcases B.properties m with ⟨_, _, _, _, _, _, hB⟩
    exact ⟨le_trans (hA z).1 (le_max_left _ _), max_le (hA z).2 (hB z).2⟩
  have hξcontinuous (m : ℕ) : Continuous (ξ m) :=
    (A.properties m).1.max (B.properties m).1
  have hξplateauK (m : ℕ) (z : Space n × ℝ) (hz : z ∈ K) :
      A.obstacle m z = a := by
    rcases A.properties (m + 1) with ⟨_, _, _, _, _, hInterior, _⟩
    rcases A.properties m with ⟨_, _, _, _, _, _, hBounds⟩
    have hz' : z ∈ A.collars (m + 1) :=
      interior_subset (hInterior hz)
    have hlo := (A.sandwich m z).1
    rw [Set.indicator_of_mem hz'] at hlo
    exact le_antisymm (hBounds z).2 (by simpa using hlo)
  have hξplateauF (m : ℕ) (z : Space n × ℝ) (hz : z ∈ F) :
      B.obstacle m z = a := by
    rcases B.properties (m + 1) with ⟨_, _, _, _, _, hInterior, _⟩
    rcases B.properties m with ⟨_, _, _, _, _, _, hBounds⟩
    have hz' : z ∈ B.collars (m + 1) :=
      interior_subset (hInterior hz)
    have hlo := (B.sandwich m z).1
    rw [Set.indicator_of_mem hz'] at hlo
    exact le_antisymm (hBounds z).2 (by simpa using hlo)
  have hξanti (z : Space n × ℝ) : Antitone (fun m => ξ m z) := by
    intro i j hij
    exact max_le_max (A.antitone z hij) (B.antitone z hij)
  have hξlimit (z : Space n × ℝ) : Tendsto (fun m => ξ m z) atTop
      (𝓝 (a * Set.indicator (K ∪ F) (fun _ => (1 : ℝ)) z)) := by
    have hmax := (A.pointwise_limit z).max (B.pointwise_limit z)
    have htarget : max
        (a * Set.indicator K (fun _ => (1 : ℝ)) z)
        (a * Set.indicator F (fun _ => (1 : ℝ)) z) =
          a * Set.indicator (K ∪ F) (fun _ => (1 : ℝ)) z := by
      by_cases hKz : z ∈ K <;> by_cases hFz : z ∈ F <;>
      simp [Set.indicator, hKz, hFz, K, a, d.height_pos.le]
    simpa [ξ, K, a, htarget] using hmax
  have hKsubQ : K ⊆ GeneralReference.cylinder d.toReferenceCylinder := d.subset
  have hFsubQ : F ⊆ GeneralReference.cylinder d.toReferenceCylinder :=
    hFV.trans hVQ
  have hUnionCompact : IsCompact (K ∪ F) := d.isCompact.union hF
  have hUnionSubQ : K ∪ F ⊆ GeneralReference.cylinder d.toReferenceCylinder :=
    union_subset hKsubQ hFsubQ
  have hKcollarAnti : Antitone A.collars := by
    apply antitone_nat_of_succ_le
    intro m
    exact (A.nested m).trans interior_subset
  have hFcollarAnti : Antitone B.collars := by
    apply antitone_nat_of_succ_le
    intro m
    exact (B.nested m).trans interior_subset
  have hLcompact (m : ℕ) : IsCompact (L_m m) := by
    rcases A.properties m with ⟨_, _, _, _, hAcompact, _, _⟩
    rcases B.properties m with ⟨_, _, _, _, hBcompact, _, _⟩
    exact hAcompact.union hBcompact
  have hLinterior (m : ℕ) : K ∪ F ⊆ interior (L_m m) := by
    intro z hz
    rcases hz with hzK | hzF
    · rcases A.properties m with ⟨_, _, _, _, _, hInterior, _⟩
      have hz' := hInterior hzK
      exact (interior_mono (subset_union_left : A.collars m ⊆ L_m m)) hz'
    · rcases B.properties m with ⟨_, _, _, _, _, hInterior, _⟩
      have hz' := hInterior hzF
      exact (interior_mono (subset_union_right : B.collars m ⊆ L_m m)) hz'
  have hLnested (m : ℕ) : L_m (m + 1) ⊆ interior (L_m m) := by
    intro z hz
    rcases hz with hzK | hzF
    · have hz' := (A.nested m) hzK
      exact (interior_mono (subset_union_left : A.collars m ⊆ L_m m)) hz'
    · have hz' := (B.nested m) hzF
      exact (interior_mono (subset_union_right : B.collars m ⊆ L_m m)) hz'
  have hLanti : Antitone L_m := by
    apply antitone_nat_of_succ_le
    intro m
    exact hLnested m |>.trans interior_subset
  have hLintersection : (⋂ m, L_m m) = K ∪ F := by
    ext z
    constructor
    · intro hz
      have hzM : ∀ m : ℕ, z ∈ L_m m := Set.mem_iInter.mp hz
      by_contra hnot
      have hnotK : z ∉ K := by intro hzK; exact hnot (Or.inl hzK)
      have hnotF : z ∉ F := by intro hzF; exact hnot (Or.inr hzF)
      have hnotKall : ¬ ∀ m, z ∈ A.collars m := by
        intro hall
        have hnotK' : z ∉ d.compactSet := by simpa [K] using hnotK
        apply hnotK'
        rw [← A.intersection]
        exact Set.mem_iInter.mpr hall
      have hnotFall : ¬ ∀ m, z ∈ B.collars m := by
        intro hall
        apply hnotF
        rw [← B.intersection]
        exact Set.mem_iInter.mpr hall
      obtain ⟨i, hi⟩ := not_forall.mp hnotKall
      obtain ⟨j, hj⟩ := not_forall.mp hnotFall
      let m := max i j
      have hzK : z ∉ A.collars m := fun hzm => hi ((hKcollarAnti (le_max_left _ _) hzm))
      have hzF : z ∉ B.collars m := fun hzm => hj ((hFcollarAnti (le_max_right _ _) hzm))
      have hzL : z ∈ L_m m := hzM m
      exact hzL.elim hzK hzF
    · intro hz
      have hzI : ∀ m : ℕ, z ∈ L_m m := by
        intro m
        change z ∈ A.collars m ∪ B.collars m
        rcases hz with hzK | hzF
        · rcases A.properties m with ⟨_, _, _, _, _, hInterior, _⟩
          exact Or.inl (interior_subset (hInterior hzK))
        · rcases B.properties m with ⟨_, _, _, _, _, hInterior, _⟩
          exact Or.inr (interior_subset (hInterior hzF))
      exact Set.mem_iInter.mpr hzI
  have hLnear : ∀ O : Set (Space n × ℝ), IsOpen O → K ∪ F ⊆ O →
      ∀ᶠ m in atTop, L_m m ⊆ O := by
    intro O hO hKO
    have hKevent := A.eventually_subset_open O hO (fun z hz => hKO (Or.inl hz))
    have hFevent := B.eventually_subset_open O hO (fun z hz => hKO (Or.inr hz))
    filter_upwards [hKevent, hFevent] with m hmK hmF
    exact union_subset hmK hmF
  have hLsandwich (m : ℕ) (z : Space n × ℝ) :
      a * Set.indicator (L_m (m + 1)) (fun _ => (1 : ℝ)) z ≤ ξ m z ∧
        ξ m z ≤ a * Set.indicator (L_m m) (fun _ => (1 : ℝ)) z := by
    constructor
    · by_cases hzK : z ∈ A.collars (m + 1)
      · have hlow := (A.sandwich m z).1
        rw [Set.indicator_of_mem hzK] at hlow
        rw [Set.indicator_of_mem (show z ∈ L_m (m + 1) from Or.inl hzK)]
        have hlow' : a ≤ A.obstacle m z := by simpa using hlow
        calc
          a * 1 ≤ max (A.obstacle m z) (B.obstacle m z) := by
            simpa using hlow'.trans (le_max_left _ _)
          _ = ξ m z := rfl
      · by_cases hzF : z ∈ B.collars (m + 1)
        · have hlow := (B.sandwich m z).1
          rw [Set.indicator_of_mem hzF] at hlow
          rw [Set.indicator_of_mem (show z ∈ L_m (m + 1) from Or.inr hzF)]
          have hlow' : a ≤ B.obstacle m z := by simpa using hlow
          calc
            a * 1 ≤ max (A.obstacle m z) (B.obstacle m z) := by
              simpa using hlow'.trans (le_max_right _ _)
            _ = ξ m z := rfl
        · rw [Set.indicator_of_notMem (show z ∉ L_m (m + 1) from fun h => h.elim hzK hzF)]
          simp only [mul_zero]
          exact (hξbounds m z).1
    · by_cases hz : z ∈ L_m m
      · change z ∈ A.collars m ∪ B.collars m at hz
        rw [Set.indicator_of_mem hz]
        calc
          ξ m z ≤ a := (hξbounds m z).2
          _ = a * 1 := by ring
      · rw [Set.indicator_of_notMem hz]
        have hs : z ∉ tsupport (ξ m) := fun hzS => hz (hξsupportL m hzS)
        have hzero : ξ m z = 0 := image_eq_zero_of_notMem_tsupport hs
        rw [hzero]
        simp
  
  let familySet := outerPotentialSet K F
  let collarSet := outerPotentialCollar A.collars B.collars L_m
  let outerFunction := outerPotentialFunction A.obstacle B.obstacle ξ
  have hfamilyCompact (c : OuterPotentialFamily) : IsCompact (familySet c) := by
    cases c with
    | retained => exact d.isCompact
    | added => exact hF
    | union => exact hUnionCompact
  have hfamilySubsetQ (c : OuterPotentialFamily) :
      familySet c ⊆ GeneralReference.cylinder d.toReferenceCylinder := by
    cases c with
    | retained => exact hKsubQ
    | added => exact hFsubQ
    | union => exact hUnionSubQ
  have hcollarCompact (c : OuterPotentialFamily) (m : ℕ) :
          IsCompact (collarSet c m) := by
    cases c with
    | retained => exact (A.properties m).2.2.2.2.1
    | added => exact (B.properties m).2.2.2.2.1
    | union => exact hLcompact m
  have hcollarSubsetN (c : OuterPotentialFamily) (m : ℕ) :
      collarSet c m ⊆ N := by
    have hA : A.collars m ⊆ A.support := by
      rcases A.properties m with ⟨_, _, hsub, heq, _, _, _⟩
      rw [heq]
      exact hsub
    have hB : B.collars m ⊆ B.support := by
      rcases B.properties m with ⟨_, _, hsub, heq, _, _, _⟩
      rw [heq]
      exact hsub
    cases c with
    | retained => exact hA.trans subset_union_left
    | added => exact hB.trans subset_union_right
    | union => exact union_subset (hA.trans subset_union_left) (hB.trans subset_union_right)
  have hcollarSubsetQ (c : OuterPotentialFamily) (m : ℕ) :
      collarSet c m ⊆ GeneralReference.cylinder d.toReferenceCylinder :=
    (hcollarSubsetN c m).trans (hNU.trans hVQ)
  let collarDatum : OuterPotentialFamily → ℕ → GeneralReference.CapacityDatum n :=
    fun c m => capacityDatumOnCompact d (collarSet c m)
      (hcollarCompact c m) (hcollarSubsetQ c m)
  let limitDatum : OuterPotentialFamily → GeneralReference.CapacityDatum n :=
    fun c => capacityDatumOnCompact d (familySet c)
      (hfamilyCompact c) (hfamilySubsetQ c)
  have hcollarDatum (c : OuterPotentialFamily) (m : ℕ) :
      (collarDatum c m).domain = d.domain ∧
      (collarDatum c m).bottom = d.bottom ∧
      (collarDatum c m).top = d.top ∧
      (collarDatum c m).height = d.height ∧
      (collarDatum c m).compactSet = collarSet c m := by
    cases c <;> simp [collarDatum, capacityDatumOnCompact, collarSet,
      outerPotentialCollar]
  have hlimitDatum (c : OuterPotentialFamily) :
      (limitDatum c).domain = d.domain ∧
      (limitDatum c).bottom = d.bottom ∧
      (limitDatum c).top = d.top ∧
      (limitDatum c).height = d.height ∧
      (limitDatum c).compactSet = familySet c := by
    cases c <;> simp [limitDatum, capacityDatumOnCompact, familySet,
      outerPotentialSet]
  let outerDatum : OuterPotentialFamily → ℕ →
      GeneralReference.ObstacleDatum d.domain d.bottom := fun c m =>
    match c with
    | .retained =>
        ⟨A.obstacle m, fun z => ((A.properties m).2.2.2.2.2.2 z).1,
          ⟨a, by rintro _ ⟨z, rfl⟩; exact ((A.properties m).2.2.2.2.2.2 z).2⟩,
          (A.properties m).2.1,
          ((A.properties m).2.2.1).trans A.support_continuation⟩
    | .added =>
        ⟨B.obstacle m, fun z => ((B.properties m).2.2.2.2.2.2 z).1,
          ⟨a, by rintro _ ⟨z, rfl⟩; exact ((B.properties m).2.2.2.2.2.2 z).2⟩,
          (B.properties m).2.1,
          ((B.properties m).2.2.1).trans B.support_continuation⟩
    | .union =>
        ⟨ξ m, fun z => (hξbounds m z).1,
          ⟨a, by rintro _ ⟨z, rfl⟩; exact (hξbounds m z).2⟩,
          hξcompact m, (hξsupport m).trans hNU'⟩
  let limitValue : OuterPotentialFamily → Space n × ℝ → ℝ := fun c => by
    cases c with
    | retained =>
        exact Classical.choose (PParabolic.Internal.TierC.balayage_properties hn p hp
          d.domain d.bottom (GeneralReference.compactObstacle (limitDatum .retained)))
    | added =>
        exact Classical.choose (PParabolic.Internal.TierC.balayage_properties hn p hp
          d.domain d.bottom (GeneralReference.compactObstacle (limitDatum .added)))
    | union =>
        exact Classical.choose (PParabolic.Internal.TierC.balayage_properties hn p hp
          d.domain d.bottom (GeneralReference.compactObstacle (limitDatum .union)))
  have hlimitRep (c : OuterPotentialFamily)
      (z : GeneralReference.continuation d.domain d.bottom) :
      (limitValue c z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle (limitDatum c)) z := by
    cases c with
    | retained =>
        exact (Classical.choose_spec (PParabolic.Internal.TierC.balayage_properties hn p hp
          d.domain d.bottom (GeneralReference.compactObstacle (limitDatum .retained)))).1 z
    | added =>
        exact (Classical.choose_spec (PParabolic.Internal.TierC.balayage_properties hn p hp
          d.domain d.bottom (GeneralReference.compactObstacle (limitDatum .added)))).1 z
    | union =>
        exact (Classical.choose_spec (PParabolic.Internal.TierC.balayage_properties hn p hp
          d.domain d.bottom (GeneralReference.compactObstacle (limitDatum .union)))).1 z
  have hlimitWeak (c : OuterPotentialFamily) :
      IsWeakSupersolution p U (limitValue c) :=
    by
      cases c with
      | retained => exact (Classical.choose_spec (PParabolic.Internal.TierC.balayage_properties hn p hp
          d.domain d.bottom (GeneralReference.compactObstacle (limitDatum .retained)))).2.2.1
      | added => exact (Classical.choose_spec (PParabolic.Internal.TierC.balayage_properties hn p hp
          d.domain d.bottom (GeneralReference.compactObstacle (limitDatum .added)))).2.2.1
      | union => exact (Classical.choose_spec (PParabolic.Internal.TierC.balayage_properties hn p hp
          d.domain d.bottom (GeneralReference.compactObstacle (limitDatum .union)))).2.2.1
  have hlimitGradientExists (c : OuterPotentialFamily) :
      ∃ G : Space n × ℝ → HilbertVec n,
        IsWeakSupersolutionWith p U (limitValue c) G := by
    exact (Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U (by
        change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
        exact d.domain.geometry.1.prod isOpen_Ioi) (limitValue c)).mp
        (hlimitWeak c)
  choose limitGradient hlimitWeakWith using hlimitGradientExists
  have hOuterDatumFunction (c : OuterPotentialFamily) (m : ℕ) :
      (outerDatum c m).function = outerFunction c m := by
    cases c <;> simp [outerDatum, outerFunction, outerPotentialFunction]
  have hFamilyU (c : OuterPotentialFamily) : familySet c ⊆ U := by
    cases c with
    | retained => exact hKV.trans hUD
    | added => exact hFV.trans hUD
    | union => exact union_subset (hKV.trans hUD) (hFV.trans hUD)
  have hOuterBounds (c : OuterPotentialFamily) (m : ℕ)
      (z : Space n × ℝ) : 0 ≤ outerFunction c m z ∧ outerFunction c m z ≤ a := by
    cases c with
    | retained => exact (A.properties m).2.2.2.2.2.2 z
    | added => exact (B.properties m).2.2.2.2.2.2 z
    | union => exact hξbounds m z
  have hOuterPlateau (c : OuterPotentialFamily) (m : ℕ)
      (z : Space n × ℝ) (hz : z ∈ familySet c) : outerFunction c m z = a := by
    cases c with
    | retained => exact hξplateauK m z (by simpa [familySet, outerPotentialSet, K] using hz)
    | added => exact hξplateauF m z (by simpa [familySet, outerPotentialSet] using hz)
    | union =>
        change z ∈ K ∪ F at hz
        rcases hz with hzK | hzF
        · have hB := (B.properties m).2.2.2.2.2.2 z
          change max (A.obstacle m z) (B.obstacle m z) = a
          rw [hξplateauK m z hzK]
          exact max_eq_left hB.2
        · have hA := (A.properties m).2.2.2.2.2.2 z
          change max (A.obstacle m z) (B.obstacle m z) = a
          rw [hξplateauF m z hzF]
          exact max_eq_right hA.2
  have hOuterAnti (c : OuterPotentialFamily) (z : Space n × ℝ) :
      Antitone (fun m => outerFunction c m z) := by
    cases c with
    | retained => exact A.antitone z
    | added => exact B.antitone z
    | union => exact hξanti z
  have hOuterNear (c : OuterPotentialFamily) :
      ∀ O : Set (Space n × ℝ), IsOpen O → familySet c ⊆ O →
        ∀ᶠ m in atTop, tsupport (outerFunction c m) ⊆ O := by
    cases c with
    | retained =>
        intro O hO hKO
        filter_upwards [A.eventually_subset_open O hO
          (by simpa [familySet, outerPotentialSet, K] using hKO)]
          with m hm
        rcases A.properties m with ⟨_, _, _, heq, _, _, _⟩
        simpa [outerFunction, outerPotentialFunction, heq] using hm
    | added =>
        intro O hO hFO
        filter_upwards [B.eventually_subset_open O hO
          (by simpa [familySet, outerPotentialSet] using hFO)]
          with m hm
        rcases B.properties m with ⟨_, _, _, heq, _, _, _⟩
        simpa [outerFunction, outerPotentialFunction, heq] using hm
    | union =>
        intro O hO hKO
        have hK : K ⊆ O := fun z hz => hKO (Or.inl hz)
        have hF : F ⊆ O := fun z hz => hKO (Or.inr hz)
        filter_upwards [hLnear O hO (union_subset hK hF)] with m hm
        exact (hξsupportL m).trans (by simpa [L_m] using hm)
  have hCompactLimitFunction (c : OuterPotentialFamily) :
      (GeneralReference.compactObstacle (limitDatum c)).function =
        (familySet c).indicator (fun _ => a) := by
    cases c <;> funext z <;>
      simp [GeneralReference.compactObstacle, limitDatum, capacityDatumOnCompact,
        familySet, outerPotentialSet, a]
  have hOuterLimitExists (c : OuterPotentialFamily) :
      ∃ (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n),
        (∀ m, IsWeakSupersolutionWith p U (u m) (G m)) ∧
        (∀ (m : ℕ) (z : GeneralReference.continuation d.domain d.bottom),
          (u m z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
            (outerDatum c m) z) ∧
        (∀ m, (fun z : GeneralReference.continuation d.domain d.bottom => u m z.val) =
          GeneralReference.obstaclePotential hn p hp d.domain d.bottom (outerDatum c m)) ∧
        (∀ z, z ∈ U → Antitone (fun m => u m z)) ∧
        (∀ z, z ∈ U →
          Analysis.Comparison.lowerRegularization U
            (fun y => ⨅ m, (u m y : EReal)) z = (limitValue c z : EReal)) ∧
        ∀ᵐ z ∂volume.restrict U, Tendsto (fun m => (u m z : EReal)) atTop
          (𝓝 (limitValue c z : EReal)) := by
    cases c with
    | retained =>
        exact balayage_ae_limit hn p hp d.domain d.bottom (familySet .retained)
          (hFamilyU .retained) a d.height_pos (outerFunction .retained)
          (hOuterBounds .retained) (hOuterPlateau .retained) (hOuterAnti .retained)
          (hOuterNear .retained) (fun m => outerDatum .retained m)
          (hOuterDatumFunction .retained) (GeneralReference.compactObstacle (limitDatum .retained))
          (hCompactLimitFunction .retained) (limitValue .retained) (hlimitRep .retained)
    | added =>
        exact balayage_ae_limit hn p hp d.domain d.bottom (familySet .added)
          (hFamilyU .added) a d.height_pos (outerFunction .added)
          (hOuterBounds .added) (hOuterPlateau .added) (hOuterAnti .added)
          (hOuterNear .added) (fun m => outerDatum .added m)
          (hOuterDatumFunction .added) (GeneralReference.compactObstacle (limitDatum .added))
          (hCompactLimitFunction .added) (limitValue .added) (hlimitRep .added)
    | union =>
        exact balayage_ae_limit hn p hp d.domain d.bottom (familySet .union)
          (hFamilyU .union) a d.height_pos (outerFunction .union)
          (hOuterBounds .union) (hOuterPlateau .union) (hOuterAnti .union)
          (hOuterNear .union) (fun m => outerDatum .union m)
          (hOuterDatumFunction .union) (GeneralReference.compactObstacle (limitDatum .union))
          (hCompactLimitFunction .union) (limitValue .union) (hlimitRep .union)

  have hcollarAnti (c : OuterPotentialFamily) : Antitone (collarSet c) := by
    cases c with
    | retained => exact hKcollarAnti
    | added => exact hFcollarAnti
    | union => exact hLanti
  have hcollarFamilyInterior (c : OuterPotentialFamily) (m : ℕ) :
      familySet c ⊆ interior (collarSet c m) := by
    cases c with
    | retained =>
        intro z hz
        rcases A.properties m with ⟨_, _, _, _, _, hinter, _⟩
        exact hinter (by simpa [familySet, outerPotentialSet, K] using hz)
    | added =>
        intro z hz
        rcases B.properties m with ⟨_, _, _, _, _, hinter, _⟩
        exact hinter (by simpa [familySet, outerPotentialSet] using hz)
    | union => simpa [familySet, collarSet, outerPotentialSet,
        outerPotentialCollar, L_m] using hLinterior m
  have hcollarNear (c : OuterPotentialFamily) :
      ∀ O : Set (Space n × ℝ), IsOpen O → familySet c ⊆ O →
        ∀ᶠ m in atTop, collarSet c m ⊆ O := by
    cases c with
    | retained =>
        intro O hO hKO
        have hK : K ⊆ O := by
          simpa [familySet, outerPotentialSet, K] using hKO
        filter_upwards [A.eventually_subset_open O hO hK] with m hm
        simpa [collarSet, outerPotentialCollar] using hm
    | added =>
        intro O hO hFO
        have hF : F ⊆ O := by
          simpa [familySet, outerPotentialSet] using hFO
        filter_upwards [B.eventually_subset_open O hO hF] with m hm
        simpa [collarSet, outerPotentialCollar] using hm
    | union =>
        intro O hO hKO
        have hK : K ⊆ O := fun z hz => hKO (Or.inl hz)
        have hF : F ⊆ O := fun z hz => hKO (Or.inr hz)
        filter_upwards [hLnear O hO (union_subset hK hF)] with m hm
        simpa [collarSet, outerPotentialCollar, L_m] using hm
  let collarObstacleFunction : OuterPotentialFamily → ℕ →
      Space n × ℝ → ℝ := fun c m => (collarSet c m).indicator (fun _ => a)
  have hcollarObstacleBounds (c : OuterPotentialFamily) (m : ℕ)
      (z : Space n × ℝ) : 0 ≤ collarObstacleFunction c m z ∧
        collarObstacleFunction c m z ≤ a := by
    by_cases hz : z ∈ collarSet c m <;>
      simp [collarObstacleFunction, hz, a, d.height_pos.le]
  have hcollarObstaclePlateau (c : OuterPotentialFamily) (m : ℕ)
      (z : Space n × ℝ) (hz : z ∈ familySet c) :
      collarObstacleFunction c m z = a := by
    have hz' : z ∈ collarSet c m := interior_subset (hcollarFamilyInterior c m hz)
    simp [collarObstacleFunction, hz', a]
  have hcollarObstacleAnti (c : OuterPotentialFamily) (z : Space n × ℝ) :
      Antitone (fun m => collarObstacleFunction c m z) := by
    intro i j hij
    by_cases hzi : z ∈ collarSet c i
    · have hji : z ∈ collarSet c j → z ∈ collarSet c i := fun hzj =>
        hcollarAnti c hij hzj
      by_cases hzj : z ∈ collarSet c j <;>
        simp [collarObstacleFunction, hzi, hzj, a, d.height_pos.le]
    · have hzj : z ∉ collarSet c j := fun hzj => hzi (hcollarAnti c hij hzj)
      simp [collarObstacleFunction, hzi, hzj, a]
  have hcollarObstacleSupport (c : OuterPotentialFamily) (m : ℕ) :
      tsupport (collarObstacleFunction c m) ⊆ collarSet c m := by
    change closure (Function.support (collarObstacleFunction c m)) ⊆ collarSet c m
    exact closure_minimal Set.support_indicator_subset (hcollarCompact c m).isClosed
  have hcollarObstacleNear (c : OuterPotentialFamily) :
      ∀ O : Set (Space n × ℝ), IsOpen O → familySet c ⊆ O →
        ∀ᶠ m in atTop, tsupport (collarObstacleFunction c m) ⊆ O := by
    intro O hO hKO
    filter_upwards [hcollarNear c O hO hKO] with m hm
    exact (hcollarObstacleSupport c m).trans hm
  have hcollarLimitExists (c : OuterPotentialFamily) :
      ∃ (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n),
        (∀ m, IsWeakSupersolutionWith p U (u m) (G m)) ∧
        (∀ (m : ℕ) (z : GeneralReference.continuation d.domain d.bottom),
          (u m z.val : EReal) = GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle (collarDatum c m)) z) ∧
        (∀ m, (fun z : GeneralReference.continuation d.domain d.bottom => u m z.val) =
          GeneralReference.obstaclePotential hn p hp d.domain d.bottom
            (GeneralReference.compactObstacle (collarDatum c m))) ∧
        (∀ z, z ∈ U → Antitone (fun m => u m z)) ∧
        (∀ z, z ∈ U →
          Analysis.Comparison.lowerRegularization U
            (fun y => ⨅ m, (u m y : EReal)) z = (limitValue c z : EReal)) ∧
        ∀ᵐ z ∂volume.restrict U, Tendsto (fun m => (u m z : EReal)) atTop
          (𝓝 (limitValue c z : EReal)) := by
    cases c with
    | retained =>
        exact balayage_ae_limit hn p hp d.domain d.bottom (familySet .retained)
          (hFamilyU .retained) a d.height_pos (collarObstacleFunction .retained)
          (hcollarObstacleBounds .retained) (hcollarObstaclePlateau .retained)
          (hcollarObstacleAnti .retained)
          (hcollarObstacleNear .retained)
          (fun m => GeneralReference.compactObstacle (collarDatum .retained m))
          (by intro m; funext z; simp [GeneralReference.compactObstacle,
            collarDatum, capacityDatumOnCompact, collarObstacleFunction,
            collarSet, outerPotentialCollar, a])
          (GeneralReference.compactObstacle (limitDatum .retained))
          (hCompactLimitFunction .retained) (limitValue .retained) (hlimitRep .retained)
    | added =>
        exact balayage_ae_limit hn p hp d.domain d.bottom (familySet .added)
          (hFamilyU .added) a d.height_pos (collarObstacleFunction .added)
          (hcollarObstacleBounds .added) (hcollarObstaclePlateau .added)
          (hcollarObstacleAnti .added)
          (hcollarObstacleNear .added)
          (fun m => GeneralReference.compactObstacle (collarDatum .added m))
          (by intro m; funext z; simp [GeneralReference.compactObstacle,
            collarDatum, capacityDatumOnCompact, collarObstacleFunction,
            collarSet, outerPotentialCollar, a])
          (GeneralReference.compactObstacle (limitDatum .added))
          (hCompactLimitFunction .added) (limitValue .added) (hlimitRep .added)
    | union =>
        exact balayage_ae_limit hn p hp d.domain d.bottom (familySet .union)
          (hFamilyU .union) a d.height_pos (collarObstacleFunction .union)
          (hcollarObstacleBounds .union) (hcollarObstaclePlateau .union)
          (hcollarObstacleAnti .union)
          (hcollarObstacleNear .union)
          (fun m => GeneralReference.compactObstacle (collarDatum .union m))
          (by intro m; funext z; simp [GeneralReference.compactObstacle,
            collarDatum, capacityDatumOnCompact, collarObstacleFunction,
            collarSet, outerPotentialCollar, a])
          (GeneralReference.compactObstacle (limitDatum .union))
          (hCompactLimitFunction .union) (limitValue .union) (hlimitRep .union)

  choose outerValue outerGradient outerWeak outerRep outerCharacterization outerAntitone
    outerRegularization outerAE
    using hOuterLimitExists
  choose collarValue collarGradient collarWeak collarRep collarCharacterization collarAntitone
    collarRegularization collarAE
    using hcollarLimitExists

  have hcollarRepOwn (c : OuterPotentialFamily) (m : ℕ)
      (z : GeneralReference.continuation (collarDatum c m).domain
        (collarDatum c m).bottom) :
      (collarValue c m z.val : EReal) =
        GeneralReference.balayage p (collarDatum c m).domain (collarDatum c m).bottom
          (GeneralReference.compactObstacle (collarDatum c m)) z := by
    cases c with
    | retained => exact collarRep .retained m z
    | added => exact collarRep .added m z
    | union => exact collarRep .union m z
  have hcollarCharacterization (c : OuterPotentialFamily) (m : ℕ) :
      (fun z : GeneralReference.continuation (collarDatum c m).domain
        (collarDatum c m).bottom => collarValue c m z.val) =
        GeneralReference.continuationPotential hn p hp (collarDatum c m) := by
    apply (GeneralReference.continuationPotential_characterization hn p hp
      (collarDatum c m) (fun z => collarValue c m z.val)).mp
    exact hcollarRepOwn c m
  have hlimitRepOwn (c : OuterPotentialFamily)
      (z : GeneralReference.continuation (limitDatum c).domain (limitDatum c).bottom) :
      (limitValue c z.val : EReal) =
        GeneralReference.balayage p (limitDatum c).domain (limitDatum c).bottom
          (GeneralReference.compactObstacle (limitDatum c)) z := by
    cases c with
    | retained => exact hlimitRep .retained z
    | added => exact hlimitRep .added z
    | union => exact hlimitRep .union z
  have hlimitCharacterizationOwn (c : OuterPotentialFamily) :
      (fun z : GeneralReference.continuation (limitDatum c).domain
        (limitDatum c).bottom => limitValue c z.val) =
        GeneralReference.continuationPotential hn p hp (limitDatum c) := by
    apply (GeneralReference.continuationPotential_characterization hn p hp
      (limitDatum c) (fun z => limitValue c z.val)).mp
    exact hlimitRepOwn c

  refine ⟨ξ, L_m, N, rfl, hNcompact, hNU, hNU', ?_, ?_, hξanti, hξlimit,
    ?_, ?_, hLnested, hLintersection, hLnear, hLsandwich, ?_⟩
  · intro m z
    rfl
  · intro m
    exact ⟨hξcontinuous m, hξcompact m, hξsupport m, hξbounds m⟩
  · intro m
    rfl
  · intro m
    exact ⟨hLcompact m, hLinterior m⟩
  · refine ⟨outerDatum, collarDatum, limitDatum, outerValue, outerGradient,
      collarValue, collarGradient, limitValue, limitGradient, ?_⟩
    refine ⟨hOuterDatumFunction, outerWeak, outerRep, outerCharacterization,
      hcollarDatum, collarWeak, hcollarRepOwn, hcollarCharacterization,
      hlimitDatum, hlimitWeakWith, hlimitRepOwn, hlimitCharacterizationOwn,
      outerAntitone, collarAntitone, outerRegularization, collarRegularization,
      outerAE, collarAE⟩

/-! Canonical potential limits for one or two outer compact obstacles. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
end PParabolic.Internal.TierC.CapacityAddedTimeSlice
