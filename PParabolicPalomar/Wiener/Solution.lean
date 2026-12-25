/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PParabolicPalomar.Wiener.Vocabulary
import PParabolic.Coefficient.Capacity.Characterization
import PParabolic.Coefficient.Wiener.Criterion.WienerCriterion
import PParabolic.Coefficient.Wiener.Criterion.WienerCriterionIntrinsic
import PParabolic.Coefficient.Wiener.Criterion.WienerCriterionCapacityDifference
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity

/-! The three standalone statements follow by transport to the coefficient Wiener
theorems. The two capacity formulas identify the literal reductions and masses. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace PParabolicPalomar.Wiener

variable {n : ℕ}

private abbrev Exponent.toLibrary (p : Exponent) : PParabolic.Exponent :=
  ⟨p.val, p.one_lt⟩

private def PerronDomain.toLibrary (Θ : PerronDomain n) : PParabolic.Coefficient.PerronDomain n :=
  ⟨Θ.carrier, Θ.isOpen, Θ.nonempty, Θ.isBounded⟩

private theorem IsWienerStructure.toLibrary {p : Exponent} {ν Λ : ℝ}
    {ν₁ : 2 < p.val → ℝ} {A : StructureOperator n} (h : IsWienerStructure p ν Λ ν₁ A) :
    PParabolic.IsWienerStructure p.toLibrary ν Λ
      (PParabolic.Coefficient.wienerMonotonicityConstant p.toLibrary ν₁) A where
  ν_pos := h.ν_pos
  Λ_pos := h.Λ_pos
  measurable := h.measurable
  continuous := h.continuous
  coercive := h.coercive
  growth := h.growth
  strictMono := h.strictMono
  odd := h.odd
  ν₁_pos := by
    unfold PParabolic.Coefficient.wienerMonotonicityConstant
    split
    · exact h.ν₁_pos _
    · exact zero_lt_one
  uniformMono := by
    intro hp
    rw [PParabolic.Coefficient.wienerMonotonicityConstant_of_two_lt _ hp]
    exact h.uniformMono hp

section Weak

variable {p : Exponent} {A : StructureOperator n} {U : Set (Space n × ℝ)}
  {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}

private theorem hasWeakGradientOn_iff {D : Set (Space n)} {w : Space n → ℝ}
    {H : Space n → HilbertVec n} (hD : IsOpen D) (hw : MemLp w p.q (volume.restrict D))
    (hH : MemLp H p.q (volume.restrict D)) :
    HasWeakGradientOn D w (fun x i => H x i) ↔
      PParabolic.FunctionSpaces.HasWeakGradientOn D w (fun x i => H x i) :=
  have hp : 1 ≤ p.q := (inferInstance : Fact (1 ≤ p.q)).out
  ⟨fun h => h.2.2.2, fun h =>
    ⟨hD, locallyIntegrableOn_of_locallyIntegrable_restrict (hw.locallyIntegrable hp),
      fun i => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hH.continuousLinearMap_comp (PiLp.proj (𝕜 := ℝ) 2 _ i)).locallyIntegrable hp), h⟩⟩

private theorem hasEnergyOn_iff {D : Set (Space n)} {b T : ℝ}
    (hD : IsOpen D) (hb : b < T) (hc : IsCompact (closure (spaceTimeCylinder hD hb))) :
    HasEnergyOn p hD hb u G ↔ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p.toLibrary D b T u G := by
  refine ⟨fun h => ⟨h.value_memLp, h.gradient_memLp, h.weakGradient.mono fun _ ht => ht.2.2.2⟩, ?_⟩
  intro h
  have hBounded : Bornology.IsBounded D :=
    (hc.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr hb)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  refine ⟨h.value_memLp, h.gradient_memLp, ?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p.toLibrary h.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p.toLibrary h.gradient_memLp,
    h.weakGradient] with t hu hG hgrad
  exact (hasWeakGradientOn_iff (p := p) hD hu hG).mpr hgrad

private theorem hasCoherentSpatialGradient_iff (hU : IsOpen U) :
    HasCoherentSpatialGradient p hU u G ↔
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p.toLibrary U u G :=
  ⟨fun h => ⟨h.1, fun D hD b T hb hc hU => (hasEnergyOn_iff hD hb hc).mp (h.2 D hD b T hb hc hU)⟩,
    fun h => ⟨h.1, fun D hD b T hb hc hU => (hasEnergyOn_iff hD hb hc).mpr (h.2 D hD b T hb hc hU)⟩⟩

private theorem sobolevGraph_eq {D : Set (Space n)} (hD : IsOpen D) :
    sobolevGraph p hD =
      (↑(PParabolic.FunctionSpaces.Internal.sobolevGraph p.toLibrary hD) :
        Set (PParabolic.FunctionSpaces.SobolevLpPair p.toLibrary D)) :=
  Set.ext fun z => hasWeakGradientOn_iff (p := p) hD (Lp.memLp z.fst) (Lp.memLp z.snd)

private theorem localProfile_iff {D : Set (Space n)} (hD : IsOpen D) {b T : ℝ} :
    (∃ z : ℝ → sobolevGraph p hD, MemLp z p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x, t)) ↔
    (∃ z : ℝ → PParabolic.Sobolev p.toLibrary hD, MemLp z p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x, t)) := by
  let e := Homeomorph.setCongr (sobolevGraph_eq (p := p) hD)
  constructor
  · rintro ⟨z, hz, hzu⟩
    exact ⟨e ∘ z, hz.congr_eNorm (e.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
      (Eventually.of_forall fun _ => rfl), hzu⟩
  · rintro ⟨z, hz, hzu⟩
    exact ⟨e.symm ∘ z, hz.congr_eNorm (e.symm.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
      (Eventually.of_forall fun _ => rfl), hzu⟩

private theorem hasLocalBochnerSobolev_iff (hU : IsOpen U) :
    HasLocalBochnerSobolev p hU u ↔ PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p.toLibrary U u :=
  ⟨fun h => ⟨h.1, fun D hD b T hb hc hU => (localProfile_iff hD).mp (h.2 D hD b T hb hc hU)⟩,
    fun h => ⟨h.1, fun D hD b T hb hc hU => (localProfile_iff hD).mpr (h.2 D hD b T hb hc hU)⟩⟩

private theorem weakData_iff :
    WeakData p A U u G ↔ PParabolic.Coefficient.WeakData p.toLibrary A U u G 0 :=
  ⟨fun h => ⟨h.isOpen, (hasLocalBochnerSobolev_iff h.isOpen).mp h.localBochnerSobolev,
      (hasCoherentSpatialGradient_iff h.isOpen).mp h.coherent, h.integrableTests, MemLp.zero⟩,
    fun h => ⟨h.isOpen, (hasLocalBochnerSobolev_iff h.isOpen).mpr h.localBochnerSobolev,
      (hasCoherentSpatialGradient_iff h.isOpen).mpr h.coherent, h.integrableTests⟩⟩

private theorem isWeakSolution_iff :
    IsWeakSolution p A U u ↔ PParabolic.Coefficient.IsWeakSolution p.toLibrary A U u 0 := by
  simp only [IsWeakSolution, IsWeakSolutionWith, PParabolic.Coefficient.IsWeakSolution,
    PParabolic.Coefficient.IsWeakSolutionWith, Pi.zero_apply, zero_mul, integral_zero]
  exact ⟨fun ⟨G, h, hφ⟩ => ⟨G, weakData_iff.mp h, hφ⟩,
    fun ⟨G, h, hφ⟩ => ⟨G, weakData_iff.mpr h, hφ⟩⟩

private theorem isParabolic_iff :
    IsParabolic p A U u ↔ PParabolic.Coefficient.IsParabolic p.toLibrary A U u :=
  and_congr Iff.rfl isWeakSolution_iff

end Weak

section Perron

variable {p : Exponent} {A : StructureOperator n} {U : Set (Space n × ℝ)}
  {Θ : PerronDomain n}

private theorem isSuperparabolic_iff (hU : IsOpen U) {v : Space n × ℝ → EReal} :
    IsSuperparabolic p A U v ↔ PParabolic.Coefficient.Internal.IsSuperparabolic p.toLibrary A U v := by
  simp only [IsSuperparabolic, PParabolic.Coefficient.Internal.IsSuperparabolic,
    isParabolic_iff, hU, true_and]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact ⟨fun h a b s t hab hst => h ⟨a, b, s, t, hab, hst⟩,
    fun h Q => h Q.a Q.b Q.s Q.t Q.spatial_lt Q.time_lt⟩

private theorem upperPerronClass_toLibrary (f : C(frontier Θ.carrier, ℝ)) :
    upperPerronClass p A Θ f = PParabolic.Coefficient.upperPerronClass p.toLibrary A Θ.toLibrary f :=
  Set.ext fun _ => and_congr (isSuperparabolic_iff Θ.isOpen) Iff.rfl

private theorem upperPerronEnvelope_toLibrary (f : C(frontier Θ.carrier, ℝ)) :
    upperPerronEnvelope p A Θ f =
      PParabolic.Coefficient.upperPerronEnvelope p.toLibrary A Θ.toLibrary f := by
  funext z
  change (⨅ v : upperPerronClass p A Θ f, v.val z.val) =
    ⨅ v : PParabolic.Coefficient.upperPerronClass p.toLibrary A Θ.toLibrary f, v.val z.val
  rw [upperPerronClass_toLibrary]

private theorem isRegularBoundaryPoint_iff (ζ : frontier Θ.carrier) :
    IsRegularBoundaryPoint p A Θ ζ ↔
      PParabolic.Coefficient.IsRegularBoundaryPoint p.toLibrary A Θ.toLibrary ζ := by
  unfold IsRegularBoundaryPoint PParabolic.Coefficient.IsRegularBoundaryPoint
  exact forall_congr' fun f => by
    rw [upperPerronEnvelope_toLibrary]
    rfl

end Perron

private def BallCondenser.toBall (d : BallCondenser n) : PParabolic.CapacityDatum n :=
  ⟨d.radius, d.bottom, d.top, d.height, d.compactSet, d.radius_pos, d.bottom_lt_top,
    d.height_pos, d.isCompact, d.subset⟩

private abbrev BallCondenser.toLibrary (d : BallCondenser n) : PParabolic.Coefficient.CapacityDatum n :=
  PParabolic.Coefficient.CapacityDatum.ofBall d.toBall

private theorem compactMajorants_toLibrary (p : Exponent) (A : StructureOperator n) (d : BallCondenser n) :
    compactMajorants p A d =
      PParabolic.Coefficient.Internal.pointwiseMajorants p.toLibrary A d.continuation
        (PParabolic.Coefficient.compactObstacle d.toLibrary).function :=
  Set.ext fun _ => and_congr (isSuperparabolic_iff d.isOpen_continuation) Iff.rfl

private theorem compactPotential_toLibrary (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [hA : IsWienerStructure p ν Λ ν₁ A] (d : BallCondenser n) (z : d.continuation) :
    let := hA.toLibrary
    compactPotential hn p hp ν Λ ν₁ A d z =
      PParabolic.Coefficient.compactPotential hn p.toLibrary hp ν Λ ν₁ A d.toLibrary z := by
  let := hA.toLibrary
  have h := (PParabolic.Coefficient.compactPotentialFormula hn p.toLibrary hp ν Λ ν₁ A d.toLibrary z).1
  apply Eq.trans _ ((congrArg EReal.toReal h).symm.trans (EReal.toReal_coe _))
  unfold compactPotential
  rw [compactMajorants_toLibrary]
  rfl

private theorem supportedSmoothPairs_toLibrary (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) :
    supportedSmoothPairs p hD = PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p.toLibrary D := by
  ext z
  constructor
  · rintro ⟨φ, hφ, hc, hs, hv, hg⟩
    refine ⟨φ, hφ, hc, hs, ?_⟩
    let pair := PParabolic.FunctionSpaces.Internal.supportedSmoothPair p.toLibrary D φ hφ hc
    change z = pair
    apply (WithLp.equiv _ _).injective
    apply Prod.ext
    · exact Lp.ext (hv.trans (MemLp.coeFn_toLp
        ((hφ.continuous.memLp_of_hasCompactSupport hc).restrict D)).symm)
    · exact Lp.ext (hg.trans (MemLp.coeFn_toLp
        (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p.toLibrary hφ hc)).symm)
  · rintro ⟨φ, hφ, hc, hs, rfl⟩
    exact ⟨φ, hφ, hc, hs,
      MemLp.coeFn_toLp ((hφ.continuous.memLp_of_hasCompactSupport hc).restrict D),
      MemLp.coeFn_toLp (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p.toLibrary hφ hc)⟩

private theorem zeroTraceGraph_toLibrary (p : Exponent) {D : Set (Space n)} (hD : IsOpen D) :
    zeroTraceGraph p hD =
      (↑(PParabolic.FunctionSpaces.zeroTraceGraph p.toLibrary hD) :
        Set (PParabolic.FunctionSpaces.SobolevLpPair p.toLibrary D)) := by
  rw [zeroTraceGraph, supportedSmoothPairs_toLibrary,
    PParabolic.FunctionSpaces.Internal.zeroTraceGraph_eq_closure_supportedSmoothPairs]
  rfl

private theorem zeroProfile_toLibrary (p : Exponent) (d : BallCondenser n)
    (u : Space n × ℝ → ℝ) :
    (∃ w : ℝ → zeroTraceGraph p (isOpen_euclideanBall d.radius_pos),
      MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict (euclideanBall d.radius_pos)]
          (fun x => u (x, t))) ↔
    (∃ w : ℝ → PParabolic.SobolevZero p.toLibrary d.toLibrary.domain.isOpen,
      MemLp w p.q (volume.restrict (Ioi d.bottom)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
        ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict (euclideanBall d.radius_pos)]
          (fun x => u (x, t))) := by
  let e := Homeomorph.setCongr (zeroTraceGraph_toLibrary p (isOpen_euclideanBall (n := n) d.radius_pos))
  constructor
  · rintro ⟨w, hw, hwu⟩
    exact ⟨e ∘ w, hw.congr_eNorm (e.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (Eventually.of_forall fun _ => rfl), hwu⟩
  · rintro ⟨w, hw, hwu⟩
    exact ⟨e.symm ∘ w, hw.congr_eNorm (e.symm.continuous.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (Eventually.of_forall fun _ => rfl), hwu⟩

private theorem hasZeroReferenceValues_toLibrary (p : Exponent) (d : BallCondenser n)
    (u : Space n × ℝ → ℝ) :
    HasZeroReferenceValues p d u ↔
      PParabolic.Coefficient.HasZeroReferenceValues p.toLibrary d.toLibrary.domain d.bottom u :=
  ⟨fun ⟨hm, hz, hi⟩ => ⟨hm, (zeroProfile_toLibrary p d u).mp hz, hi⟩,
    fun ⟨hm, hz, hi⟩ => ⟨hm, (zeroProfile_toLibrary p d u).mpr hz, hi⟩⟩

private theorem isRieszMeasure_toLibrary (p : Exponent) (A : StructureOperator n)
    {U : Set (Space n × ℝ)} (hU : IsOpen U) (u : Space n × ℝ → ℝ) (μ : Measure U) :
    IsRieszMeasure p A hU u μ ↔ PParabolic.Coefficient.IsRieszMeasure p.toLibrary A U u μ :=
  exists_congr fun _ => and_congr weakData_iff Iff.rfl

private theorem admissibleCapacityMasses_toLibrary (p : Exponent) (A : StructureOperator n)
    (d : BallCondenser n) :
    admissibleCapacityMasses p A d = PParabolic.Coefficient.admissibleCapacityMasses p.toLibrary A d.toLibrary := by
  ext m
  unfold admissibleCapacityMasses PParabolic.Coefficient.admissibleCapacityMasses
    PParabolic.Coefficient.admissibleSources
  refine exists_congr fun μ => ?_
  rw [← and_assoc]
  refine and_congr (and_congr Iff.rfl ?_) Iff.rfl
  exact exists_congr fun u =>
    and_congr Iff.rfl (and_congr (isRieszMeasure_toLibrary p A d.isOpen_continuation u μ)
      (hasZeroReferenceValues_toLibrary p d u))

private theorem parabolicCapacity_toLibrary (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [hA : IsWienerStructure p ν Λ ν₁ A] (d : BallCondenser n) :
    let := hA.toLibrary
    parabolicCapacity hn p hp ν Λ ν₁ A d =
      PParabolic.Coefficient.parabolicCapacity hn p.toLibrary hp ν Λ ν₁ A d.toLibrary := by
  let := hA.toLibrary
  obtain ⟨⟨hpos, _⟩, h⟩ :=
    PParabolic.Coefficient.parabolicCapacityFormula hn p.toLibrary hp ν Λ ν₁ A d.toLibrary
  unfold parabolicCapacity
  rw [admissibleCapacityMasses_toLibrary, ← h, ENNReal.toReal_ofReal hpos]

section Terms
variable (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
  (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
  [hA : IsWienerStructure p ν Λ ν₁ A] (Θ : PerronDomain n) (a : ℝ) (ha : 0 < a)

private theorem potentialWienerTerm_toLibrary :
    let := hA.toLibrary
    potentialWienerTerm hn p hp ν Λ ν₁ A Θ a ha =
      PParabolic.Coefficient.potentialWienerTerm hn p.toLibrary hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha := by
  let := hA.toLibrary
  funext j
  unfold potentialWienerTerm
  rw [compactPotential_toLibrary]
  rfl

private theorem intrinsicWienerTerm_toLibrary (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar) :
    let := hA.toLibrary
    intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ L Cstar hL hC a ha =
      PParabolic.Coefficient.intrinsicWienerTerm hn p.toLibrary hp ν Λ ν₁ A
        Θ.carrier Θ.isOpen L Cstar hL hC a ha := by
  let := hA.toLibrary
  funext j
  unfold intrinsicWienerTerm
  simp only [parabolicCapacity_toLibrary]
  rfl

private theorem capacityDifferenceWienerTerm_toLibrary :
    let := hA.toLibrary
    capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ a ha =
      PParabolic.Coefficient.capacityDifferenceWienerTerm hn p.toLibrary hp ν Λ ν₁ A
        Θ.carrier Θ.isOpen a ha := by
  let := hA.toLibrary
  funext j
  unfold capacityDifferenceWienerTerm
  dsimp only
  simp only [parabolicCapacity_toLibrary]
  rfl

end Terms

private theorem divergesWienerSeries_iff (f : {j : ℕ // 0 < j} → ℝ) :
    DivergesWienerSeries f ↔ PParabolic.Coefficient.DivergesWienerSeries f :=
  Iff.rfl

public section

/-- Theorem 1.3, the prescribed potential criterion. -/
theorem wienerCriterion (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ ν₁ A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a),
        DivergesWienerSeries (potentialWienerTerm hn p hp ν Λ ν₁ A Θ a ha) := by
  let := IsWienerStructure.toLibrary ‹IsWienerStructure p ν Λ ν₁ A›
  simpa only [isRegularBoundaryPoint_iff, divergesWienerSeries_iff, potentialWienerTerm_toLibrary]
    using! PParabolic.Coefficient.wienerCriterion hn p.toLibrary hp ν Λ ν₁ A Θ.toLibrary hzero

/-- Theorem 1.3, the intrinsic criterion with constants uniform over fields, domains and heights. -/
theorem wienerCriterion_intrinsic (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ (L Cstar : ℝ) (hL : 4 < L) (hC : 0 < Cstar),
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ ν₁ A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          ∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ L Cstar hL hC a ha)) ∧
        (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          ∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ L Cstar hL hC (1 / (k : ℝ)) (by positivity))) := by
  obtain ⟨L, Cstar, hL, hC, h⟩ :=
    PParabolic.Coefficient.wienerCriterion_intrinsic (n := n) hn p.toLibrary hp ν Λ ν₁
  refine ⟨L, Cstar, hL, hC, fun A hA Θ hzero => ?_⟩
  let := hA.toLibrary
  simpa only [isRegularBoundaryPoint_iff, divergesWienerSeries_iff, intrinsicWienerTerm_toLibrary]
    using! h A Θ.toLibrary hzero

/-- Theorem 1.3, the capacity-difference criterion and its reciprocal-height form. -/
theorem wienerCriterion_capacityDifference (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ ν₁ A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
        (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ a ha)) ∧
    (IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      ∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
        (capacityDifferenceWienerTerm hn p hp ν Λ ν₁ A Θ (1 / (k : ℝ)) (by positivity))) := by
  let := IsWienerStructure.toLibrary ‹IsWienerStructure p ν Λ ν₁ A›
  simpa only [isRegularBoundaryPoint_iff, divergesWienerSeries_iff, capacityDifferenceWienerTerm_toLibrary]
    using! PParabolic.Coefficient.wienerCriterion_capacityDifference hn p.toLibrary hp ν Λ ν₁ A
      Θ.toLibrary hzero

end

end PParabolicPalomar.Wiener
