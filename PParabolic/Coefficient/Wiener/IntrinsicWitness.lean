/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Perron.Coefficient.Vocabulary
public import PParabolic.Boundary.Coefficient.Selection.IntrinsicWitness
public import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization
public import PParabolic.Coefficient.Wiener.Terms.DivergesWienerSeries
public import PParabolic.Coefficient.Wiener.Terms.IntrinsicWienerTerm
public import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization
import PParabolic.Boundary.Sufficiency.HeightReduction
import PParabolic.Coefficient.Reception.Approximation
import PParabolic.Coefficient.Foundations.WienerSeries

/-! The structural intrinsic witness and prototype transport for `def:weak-solutions`,
`def:superparabolic`, `def:perron`, `def:regularity`, the capacity test and reception. -/

public section

open Set
open PParabolic.Analysis.Comparison (comparisonBox)
open PParabolic.Coefficient.Internal

namespace PParabolic.Coefficient.Internal

variable {n : ℕ}

/-- The structural reception witness fixes the reference radius for every intrinsic trial. -/
theorem intrinsicWitnessBinding (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ w : IntrinsicConstants, (p.val < 2 → w.L = 9 * Real.sqrt n) ∧
      (∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A], ReceptionAt p A w) ∧
      ∀ (Θ : Set (Space n × ℝ)) (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a)
        (j : {j : ℕ // 0 < j}) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a),
        (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha j q hq hqa).radius =
          8 * w.L * intrinsicRadius p j.val q hq := by
  obtain ⟨w, hsing, hrec⟩ := Internal.receptionStructuralConstants hn p hp ν Λ ν₁
  exact ⟨w, hsing, hrec, fun _ _ _ _ _ _ _ _ => rfl⟩

set_option linter.unusedVariables false in
/-- At the p-Laplace field, the comparison solutions, Perron classes and envelopes,
and regularity at the origin in `def:regularity` agree with the prototype. -/
theorem prototypeRegularityTransport (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (∀ (lo hi : Space n) (b c : ℝ) (u : (Space n × ℝ) → ℝ),
      Coefficient.IsParabolic p (pLaplace p) (comparisonBox lo hi b c) u ↔
        PParabolic.IsPParabolic p (comparisonBox lo hi b c) u) ∧
    (∀ f : C(frontier Θ.carrier, ℝ),
      Coefficient.upperPerronClass p (pLaplace p) Θ f =
        PParabolic.upperPerronClass p Θ.carrier f ∧
      Coefficient.lowerPerronClass p (pLaplace p) Θ f =
        PParabolic.lowerPerronClass p Θ.carrier f ∧
      (∀ z : Θ.carrier,
        Coefficient.upperPerronEnvelope p (pLaplace p) Θ f z =
          PParabolic.upperPerronEnvelope p Θ.carrier f z.val ∧
        Coefficient.lowerPerronEnvelope p (pLaplace p) Θ f z =
          PParabolic.lowerPerronEnvelope p Θ.carrier f z.val)) ∧
    (Coefficient.IsRegularBoundaryPoint p (pLaplace p) Θ ⟨0, hzero⟩ ↔
      PParabolic.IsRegularBoundaryPoint p Θ.carrier ⟨0, hzero⟩) := by
  refine ⟨?_, ?_, _root_.PParabolic.Coefficient.isRegularBoundaryPoint_pLaplace p Θ ⟨0, hzero⟩⟩
  · intro lo hi b c u
    exact isParabolic_pLaplace_of_isOpen
      ((Equation.Internal.Comparison.spatialBox_isOpen lo hi).prod isOpen_Ioo)
  · intro f
    exact ⟨_root_.PParabolic.Coefficient.upperPerronClass_pLaplace p Θ f, _root_.PParabolic.Coefficient.lowerPerronClass_pLaplace p Θ f,
      fun z => ⟨congrFun (_root_.PParabolic.Coefficient.upperPerronEnvelope_pLaplace p Θ f) z,
        congrFun (_root_.PParabolic.Coefficient.lowerPerronEnvelope_pLaplace p Θ f) z⟩⟩

/-- The selected real coefficient capacity agrees with the prototype mass on the same ball datum. -/
private theorem parabolic_capacity_p_laplace_toReal (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (b : PParabolic.CapacityDatum n) :
    letI := isWienerStructure_pLaplace_normalized (n := n) p
    Coefficient.parabolicCapacity hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
        (pLaplace p) (CapacityDatum.ofBall b) =
      (PParabolic.parabolicCapacity hn p hp b).toReal := by
  let inst := isWienerStructure_pLaplace_normalized (n := n) p
  have hm := ((parabolicCapacity_characterization hn p hp 1 1
    (fun _ => (2 : ℝ) ^ (2 - p.val)) (pLaplace p) (CapacityDatum.ofBall b) _).mpr rfl).1
  exact (isRealCapacity_pLaplace_ofBall hn p hp b _).mp hm

/-- At each positive index, the trial data, strict capacity test and Wiener term
agree with the prototype at the supplied certificate. -/
theorem prototypePositiveIndexTerm (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (c : IntrinsicWienerCertificate hn p hp) (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 0 < j}) :
    letI := isWienerStructure_pLaplace_normalized (n := n) p
    let w := IntrinsicConstants.ofCertificate c
    let T : IntrinsicData n p :=
      ⟨Θ.carrier, c.L, c.Cstar, Θ.isOpen, Θ.isBounded, hzero, c.hL, c.hC, c.singular_L⟩
    (∀ (q : ℝ) (hq : 0 < q) (hqa : q ≤ a),
      let d := intrinsicCapacityData p Θ.carrier Θ.isOpen c.L c.hL a ha j q hq hqa
      let e := Capacity.Sufficiency.intrinsicCapacityData T a ha j.val q hq
      d = e ∧
        Coefficient.parabolicCapacity hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
          (pLaplace p) (CapacityDatum.ofBall d) =
          (PParabolic.parabolicCapacity hn p hp e).toReal ∧
        (c.Cstar * q * (intrinsicRadius p j.val q hq) ^ n <
            Coefficient.parabolicCapacity hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
              (pLaplace p) (CapacityDatum.ofBall d) ↔
          c.Cstar * q * (intrinsicRadius p j.val q hq) ^ n <
            (PParabolic.parabolicCapacity hn p hp e).toReal)) ∧
    intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val)) (pLaplace p)
        Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j =
      PParabolic.intrinsicWienerTerm hn p hp T a ha j.val := by
  intro w T
  let inst := isWienerStructure_pLaplace_normalized (n := n) p
  have hcapacity (q : ℝ) (hq : 0 < q) (hqa : q ≤ a) :
      Coefficient.parabolicCapacity hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
        (pLaplace p) (CapacityDatum.ofBall
          (intrinsicCapacityData p Θ.carrier Θ.isOpen c.L c.hL a ha j q hq hqa)) =
        (PParabolic.parabolicCapacity hn p hp
          (Capacity.Sufficiency.intrinsicCapacityData T a ha j.val q hq)).toReal :=
    parabolic_capacity_p_laplace_toReal hn p hp _
  constructor
  · intro q hq hqa d e
    exact ⟨rfl, hcapacity q hq hqa, by rw [hcapacity q hq hqa]⟩
  · unfold Coefficient.intrinsicWienerTerm PParabolic.intrinsicWienerTerm
    unfold Capacity.Internal.Legacy.Sufficiency.omega_a
    refine congrArg (fun A : Set ℝ => sSup (A ∪ {0})) ?_
    ext q
    change (∃ (hq : 0 < q) (hqa : q ≤ a),
      c.Cstar * q * (intrinsicRadius p j.val q hq) ^ n <
        Coefficient.parabolicCapacity hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
          (pLaplace p) (CapacityDatum.ofBall
            (intrinsicCapacityData p Θ.carrier Θ.isOpen c.L c.hL a ha j q hq hqa))) ↔
      1 ≤ j.val ∧ ∃ hq : 0 < q, q ≤ a ∧
        c.Cstar * q * (intrinsicRadius p j.val q hq) ^ n <
          (PParabolic.parabolicCapacity hn p hp
            (Capacity.Sufficiency.intrinsicCapacityData T a ha j.val q hq)).toReal
    constructor
    · rintro ⟨hq, hqa, hmass⟩
      exact ⟨j.property, hq, hqa, (hcapacity q hq hqa) ▸ hmass⟩
    · rintro ⟨_, hq, hqa, hmass⟩
      exact ⟨hq, hqa, (hcapacity q hq hqa).symm ▸ hmass⟩

/-- Separate the prototype term at zero and transport divergence at the same
certificate witness to the series over positive paper indices. -/
theorem prototypePositiveIndexTransport (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (c : IntrinsicWienerCertificate hn p hp) (Θ : PerronDomain n)
    (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) (a : ℝ) (ha : 0 < a) :
    letI := isWienerStructure_pLaplace_normalized (n := n) p
    let w := IntrinsicConstants.ofCertificate c
    let T : IntrinsicData n p :=
      ⟨Θ.carrier, c.L, c.Cstar, Θ.isOpen, Θ.isBounded, hzero, c.hL, c.hC, c.singular_L⟩
    (∀ N : ℕ,
      (∑ j ∈ Finset.range (N + 1), PParabolic.intrinsicWienerTerm hn p hp T a ha j) =
        PParabolic.intrinsicWienerTerm hn p hp T a ha 0 +
          ∑ j ∈ Finset.range N,
            intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
              (pLaplace p) Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
              ⟨j + 1, Nat.succ_pos j⟩) ∧
    (DivergesWienerSeries
        (intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
          (pLaplace p) Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha) ↔
      ¬ Summable (PParabolic.intrinsicWienerTerm hn p hp T a ha)) := by
  intro w T
  have hterm (j : {j : ℕ // 0 < j}) := (prototypePositiveIndexTerm hn p hp c Θ hzero a ha j).2
  constructor
  · intro N
    let g := PParabolic.intrinsicWienerTerm hn p hp T a ha
    calc
      (∑ j ∈ Finset.range (N + 1), g j) = g 0 + ∑ j ∈ Finset.range N, g (j + 1) :=
        (Finset.sum_range_succ' g N).trans (add_comm _ _)
      _ = _ := congrArg (g 0 + ·)
        (Finset.sum_congr rfl fun j _ => (hterm ⟨j + 1, Nat.succ_pos j⟩).symm)
  · exact divergesWienerSeries_iff_not_summable_prototype
      (fun j => (Capacity.Sufficiency.intrinsic_wiener_term_bounds hn p hp T a ha j).1) hterm

/-- The prototype reception bound transports through the real capacity and the
finite-cylinder restriction of the real compact potential at the same witness. -/
theorem prototypeReceptionTransport (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (c : IntrinsicWienerCertificate hn p hp) (q : ℝ) (hq : 0 < q) (r : ℝ) (hr : 0 < r) :
    letI := isWienerStructure_pLaplace_normalized (n := n) p
    let w := IntrinsicConstants.ofCertificate c
    let s := q ^ (2 - p.val) * r ^ p.val
    ∀ (hs : 0 < s) (K : Set (Space n × ℝ)) (hK : IsCompact K) (hstrip : K ⊆ pastStrip n r s)
      (a : ℝ) (ha : 0 < a),
      let b := intrinsicBallDatum w a r s ha hr hs K hK hstrip
      let d := CapacityDatum.ofBall b
      (Coefficient.parabolicCapacity hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
        (pLaplace p) d = (PParabolic.parabolicCapacity hn p hp b).toReal) ∧
      (∀ z : cylinder d.toReferenceCylinder,
        (Coefficient.compactPotential hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
          (pLaplace p) d (d.toReferenceCylinder.rayInclusion z) : EReal) =
          PParabolic.capacitaryPotential p b z) ∧
      (w.Cstar * q * r ^ n <
        Coefficient.parabolicCapacity hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
          (pLaplace p) d → ReceivesOn p (pLaplace p) w q r s d) ∧
      (p.val < 2 → w.L = 8) := by
  intro w s hs K hK hstrip a ha b d
  let inst := isWienerStructure_pLaplace_normalized (n := n) p
  have hcap :
      Coefficient.parabolicCapacity hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
        (pLaplace p) d = (PParabolic.parabolicCapacity hn p hp b).toReal :=
    parabolic_capacity_p_laplace_toReal hn p hp b
  refine ⟨hcap, ?_, ?_, c.singular_L⟩
  · intro z
    have hpot := (compactPotential_characterization hn p hp 1 1
      (fun _ => (2 : ℝ) ^ (2 - p.val)) (pLaplace p) d _).mpr rfl
    exact (hpot (d.toReferenceCylinder.rayInclusion z)).1.trans
      (cylinderReduction_pLaplace_ofBall p b z)
  · intro hm
    have hrec : ReceptionAt p (pLaplace p) w :=
      (receptionAt_pLaplace_iff hn p hp w).mpr c.reception
    have hreal := (isRealCapacity_pLaplace_ofBall hn p hp b _).mpr rfl
    exact hrec q r hq hr hs K hK hstrip a ha
      ⟨_, hreal, by simpa only [mul_assoc, hcap] using hm⟩

/-- Reception, both regularity tests and height monotonicity transport at the supplied
prototype certificate. -/
theorem prototypeWitnessTransport (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (c : IntrinsicWienerCertificate hn p hp) :
    letI := isWienerStructure_pLaplace_normalized (n := n) p
    let w := IntrinsicConstants.ofCertificate c
    (p.val < 2 → w.L = 8) ∧ ReceptionAt p (pLaplace (n := n) p) w ∧
      ∀ (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        (Coefficient.IsRegularBoundaryPoint p (pLaplace p) Θ ⟨0, hzero⟩ ↔
          (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
              (pLaplace p) Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha))) ∧
        (Coefficient.IsRegularBoundaryPoint p (pLaplace p) Θ ⟨0, hzero⟩ ↔
          (∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
              (pLaplace p) Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos
              (1 / (k : ℝ)) (by positivity)))) ∧
        (∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b), a ≤ b → ∀ j : {j : ℕ // 0 < j},
          intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
              (pLaplace p) Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j ≤
            intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
              (pLaplace p) Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos b hb j) := by
  intro w
  refine ⟨c.singular_L, ?_, ?_⟩
  · intro q r hq hr hs K hK hstrip a ha d
    rintro ⟨mass, hmass, hstrict⟩
    obtain ⟨hcapacity, _, hreceive, _⟩ :=
      prototypeReceptionTransport hn p hp c q hq r hr hs K hK hstrip a ha
    apply hreceive
    rw [hcapacity, ← (isRealCapacity_pLaplace_ofBall hn p hp _ mass).mp hmass, mul_assoc]
    exact hstrict
  · intro Θ hzero
    let T := w.prototypeData p c.singular_L Θ.carrier Θ.isOpen Θ.isBounded hzero
    have hregular := (prototypeRegularityTransport hn p hp Θ hzero).2.2
    have hcriteria := c.criteria_on_same_witness Θ.carrier Θ.isOpen Θ.isBounded hzero
    have hdiv (a : ℝ) (ha : 0 < a) := (prototypePositiveIndexTransport hn p hp c Θ hzero a ha).2
    refine ⟨hregular.trans (hcriteria.1.trans ?_), hregular.trans (hcriteria.2.trans ?_), ?_⟩
    · exact forall_congr' fun a => forall_congr' fun ha => (hdiv a ha).symm
    · exact forall_congr' fun k => forall_congr' fun hk => (hdiv (1 / (k : ℝ)) (by positivity)).symm
    · intro a b ha hb hab j
      rw [(prototypePositiveIndexTerm hn p hp c Θ hzero a ha j).2,
        (prototypePositiveIndexTerm hn p hp c Θ hzero b hb j).2]
      exact (Boundary.Internal.Sufficiency.intrinsic_height_reduction hn p hp T).1
        a b ha hab j.val j.property

end PParabolic.Coefficient.Internal
