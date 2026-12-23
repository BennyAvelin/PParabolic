/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Sufficiency.Saturation
public import PParabolic.Coefficient.Wiener.Terms.PotentialWienerTerm
import PParabolic.Coefficient.Wiener.IntrinsicWitness
import PParabolic.Coefficient.Wiener.Sufficiency.Perron
import PParabolic.Coefficient.Wiener.Singular.Perron
import PParabolic.Coefficient.Wiener.Series
import PParabolic.Coefficient.Wiener.Structural
import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization

/-! Finite-union saturation and the Wiener implications at the supplied structural constants. -/

public section

open Set Filter
open scoped BigOperators Topology

namespace PParabolic.Coefficient.Internal

open PParabolic.Boundary.Internal.Sufficiency (prefixSum)

private theorem prefix_sum_castLE {N M : ℕ} (hNM : N ≤ M) (δ : Fin M → ℝ)
    (k : ℕ) (hk : k ≤ N) :
    prefixSum (fun i : Fin N => δ (Fin.castLE hNM i)) k = prefixSum δ k := by
  classical
  have hmap :
      ((Finset.univ.filter fun i : Fin N => i.val < k).map (Fin.castLEEmb hNM)) =
        Finset.univ.filter (fun i : Fin M => i.val < k) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hi
      exact ⟨⟨i.val, hi.trans_le hk⟩, hi, Fin.ext rfl⟩
  rw [prefixSum, prefixSum, ← hmap, Finset.sum_map]
  rfl

private theorem receiver_subset_trial {n : ℕ} (p : Exponent) (hp : IsWienerExponent n p)
    (w : IntrinsicConstants) (Θ : PerronDomain n) (a : ℝ) (ha : 0 < a)
    (j : {j : ℕ // 0 < j}) (q : ℝ) (hq : 0 < q) (hqa : q ≤ a)
    (V : Set (Space n × ℝ))
    (hfit :
      let s := intrinsicTime j.val
      let r := intrinsicRadius p j.val q hq
      (2 < p.val → V ⊆ euclideanBall (w.L * r) ×ˢ Ioo (-s) (s / 2)) ∧
      (p.val < 2 → V ⊆ euclideanBall r ×ˢ Ioo (-w.η * s) (w.η * s))) :
    V ⊆ cylinder (CapacityDatum.ofBall
      (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j q hq hqa)).toReferenceCylinder := by
  let r := intrinsicRadius p j.val q hq
  let s := intrinsicTime j.val
  obtain ⟨hs, hr, _⟩ : 0 < s ∧ 0 < r ∧ q ^ (2 - p.val) * r ^ p.val = s :=
    Equation.Internal.Sufficiency.intrinsic_radius_identity p j.val q hq
  have hL : 0 < w.L := by linarith [w.four_lt_L]
  have hLr : 0 < w.L * r := mul_pos hL hr
  change V ⊆ euclideanBall (8 * w.L * r) ×ˢ Ioo (-5 * s) s
  intro z hz
  change spatialLength z.1 < 8 * w.L * r ∧ -5 * s < z.2 ∧ z.2 < s
  rcases hp with hsing | hdeg
  · obtain ⟨hx, ht₁, ht₂⟩ := hfit.2 hsing.2 hz
    have hx : spatialLength z.1 < r := hx
    have hηs : w.η * s < s := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right (show w.η < 1 by
        linarith [w.η_lt_quarter]) hs
    have hrad : r < 8 * w.L * r :=
      lt_mul_of_one_lt_left hr (by linarith [w.four_lt_L])
    exact ⟨hx.trans hrad, by linarith, ht₂.trans hηs⟩
  · obtain ⟨hx, ht₁, ht₂⟩ := hfit.1 hdeg hz
    have hx : spatialLength z.1 < w.L * r := hx
    exact ⟨hx.trans (by linarith only [hLr]), by linarith, by linarith⟩

private theorem trial_datum_congr {n : ℕ} (p : Exponent) (Θ : PerronDomain n)
    (w : IntrinsicConstants) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j})
    {x y : ℝ} (hxy : x = y) (hx : 0 < x) (hxa : x ≤ a) (hy : 0 < y) (hya : y ≤ a) :
    intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j x hx hxa =
      intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j y hy hya := by
  subst y
  rfl

set_option linter.unusedVariables false in
/-- Each tail contains a finite union of successful trials with a near-saturated potential at the origin. -/
theorem _root_.PParabolic.Coefficient.Internal.structural_finite_union
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hrec : ReceptionAt p A w)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier)
    (a : ℝ) (ha : 0 < a) (H : ℝ) (hH : a < H) (Q : ReferenceCylinder n)
    (hQ : (0 : Space n × ℝ) ∈ cylinder Q)
    (hdiv : DivergesWienerSeries (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
      w.L w.Cstar w.four_lt_L w.Cstar_pos a ha)) :
    ∀ᶠ J : ℕ in atTop, ∃ d : CapacityDatum n, d.toReferenceCylinder = Q ∧ d.height = H ∧
      (∃ (I : Finset {j : ℕ // 0 < j}) (q : {j : ℕ // 0 < j} → ℝ)
        (hq : ∀ j ∈ I, 0 < q j ∧ q j ≤ a),
        (∀ j ∈ I, J ≤ j.val) ∧
        (∀ j (hj : j ∈ I),
          w.Cstar * q j * (intrinsicRadius p j.val (q j) (hq j hj).1)^n <
            parabolicCapacity hn p hp ν Λ ν₁ A (CapacityDatum.ofBall
              (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j (q j)
                (hq j hj).1 (hq j hj).2))) ∧
        d.compactSet = ⋃ j, ⋃ hj : j ∈ I,
          (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha j (q j)
            (hq j hj).1 (hq j hj).2).compactSet) ∧
      d.compactSet ⊆ Prod.snd ⁻¹' Iio (0 : ℝ) ∧
      ∃ hz : (0 : Space n × ℝ) ∈ continuation d.domain d.bottom,
        ∀ᶠ z in 𝓝 (⟨0,hz⟩ : continuation d.domain d.bottom),
          compactPotential hn p hp ν Λ ν₁ A d z ∈ Icc (H-a) H := by
  classical
  apply Filter.Eventually.of_forall
  intro J
  obtain ⟨M, fullIndices, fullQ, hfullQ, hmono, htail, hcapacity, htotal, hlocal, hnest⟩ :=
    exists_localAdmissibleChain hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen w a ha hdiv H hH Q hQ J (H - a)
  let gain (k : Fin M) : ℝ := if 2 < p.val then fullQ k else w.c₀ * fullQ k
  have hgain (k : Fin M) : 0 < gain k := by
    dsimp only [gain]
    split_ifs
    · exact (hfullQ k).1
    · exact mul_pos w.c₀_pos (hfullQ k).1
  obtain ⟨N, hN, hNM, hcross, hbefore⟩ := stopAtHeight a H ha hH M gain hgain htotal
  let cast := Fin.castLE hNM
  let indices (k : Fin N) := fullIndices (cast k)
  let q (k : Fin N) := fullQ (cast k)
  have hq (k : Fin N) : 0 < q k ∧ q k ≤ a := hfullQ (cast k)
  let e (k : Fin N) : CapacityDatum n :=
    CapacityDatum.ofBall (intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L
      a ha (indices k) (q k) (hq k).1 (hq k).2)
  let δ (k : Fin N) : ℝ := if 2 < p.val then q k else w.c₀ * q k
  let r (k : Fin N) := intrinsicRadius p (indices k).val (q k) (hq k).1
  let s (k : Fin N) := intrinsicTime (indices k).val
  have hcap (k : Fin N) :
      w.Cstar * q k * r k ^ n < parabolicCapacity hn p hp ν Λ ν₁ A (e k) :=
    hcapacity (cast k)
  have hfit (k : Fin N) : cylinder (e k).toReferenceCylinder ⊆ cylinder Q :=
    subset_closure.trans (hlocal (cast k))
  have hprefix (k : ℕ) (hk : k ≤ N) : prefixSum δ k = prefixSum gain k :=
    prefix_sum_castLE hNM gain k hk
  let last : Fin N := ⟨N - 1, by omega⟩
  have hlast_next : ¬last.val + 1 < N := by
    change ¬N - 1 + 1 < N
    omega
  obtain ⟨Qlast, hQlast, hfinal⟩ :=
    exists_finalCylinder hn p hp ν Λ ν₁ A Θ w hrec a ha (indices last) (q last)
      (hq last).1 (hq last).2 (hcap last)
  let next (k : Fin N) : ReferenceCylinder n :=
    if hk : k.val + 1 < N then (e ⟨k.val + 1, hk⟩).toReferenceCylinder else Qlast
  have hnext (k : Fin N) :
      (2 < p.val → closure (cylinder (next k)) ⊆ euclideanBall (w.L * r k) ×ˢ
        Ioo (-s k) (s k / 2)) ∧
      (p.val < 2 → closure (cylinder (next k)) ⊆ euclideanBall (r k) ×ˢ
        Ioo (-w.η * s k) (w.η * s k)) := by
    by_cases hk : k.val + 1 < N
    · simpa only [next, dif_pos hk] using
        hnest (cast k) (cast ⟨k.val + 1, hk⟩) rfl
    · have hlast : k = last := Fin.ext (by have := k.isLt; change k.val = N - 1; omega)
      rw [hlast]
      simpa only [next, dif_neg hlast_next] using hfinal
  have hnext_sub (k : Fin N) : cylinder (next k) ⊆ cylinder (e k).toReferenceCylinder :=
    (subset_closure : cylinder (next k) ⊆ closure (cylinder (next k))).trans
      (receiver_subset_trial p hp w Θ a ha (indices k) (q k) (hq k).1 (hq k).2 _ (hnext k))
  have hterminal : cylinder Qlast ⊆ cylinder Q := by
    exact (show cylinder Qlast ⊆ cylinder (e last).toReferenceCylinder by
      simpa only [next, dif_neg hlast_next] using hnext_sub last).trans (hfit last)
  let K : Set (Space n × ℝ) := ⋃ k, (e k).compactSet
  let d : CapacityDatum n :=
    ⟨Q, H, K, ha.trans hH, isCompact_iUnion (fun k => (e k).isCompact),
      iUnion_subset fun k => (e k).subset.trans (hfit k)⟩
  have hpast : d.compactSet ⊆ Prod.snd ⁻¹' Iio (0 : ℝ) := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    have ht : z.2 ≤ -2 * s k := hk.2.2.2
    have hs : 0 < s k :=
      (Equation.Internal.Sufficiency.intrinsic_radius_identity p (indices k).val (q k) (hq k).1).1
    exact ht.trans_lt (by linarith)
  have hcross' : d.height - a < prefixSum δ N := by
    rw [hprefix N le_rfl]
    exact hcross
  have hreceive := receiveIncrement hn p hp ν Λ ν₁ A Θ w hrec a ha N indices q hq Qlast hQlast
    hcap hnext
  have hmajorant :=
    iterateMajorants hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen w a ha d hH N indices q hq hN Qlast
      hfit rfl (fun k => by rw [hprefix _ k.isLt.le]; exact hbefore _ k.isLt) hcross'
      (fun k => ⟨hnext_sub k, hreceive k⟩)
  have hlower :=
    saturationBound hn p hp ν Λ ν₁ A Θ w hrec a ha hdiv d hH N indices q hq
      Qlast hQlast hterminal rfl hcross' (fun v z hz => (hmajorant v z hz).2)
  let embedding : Fin N ↪ {j : ℕ // 0 < j} :=
    ⟨indices, hmono.injective.comp (Fin.castLEEmb hNM).injective⟩
  let I := Finset.univ.map embedding
  have hI (j : {j : ℕ // 0 < j}) (hj : j ∈ I) : ∃ k : Fin N, indices k = j := by
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hj
    exact ⟨k, hk⟩
  let Qinc := Function.extend indices q (fun _ => 0)
  have hQinc (k : Fin N) : Qinc (indices k) = q k :=
    embedding.injective.extend_apply q (fun _ => 0) k
  have hQinc_bounds (j : {j : ℕ // 0 < j}) (hj : j ∈ I) :
      0 < Qinc j ∧ Qinc j ≤ a := by
    obtain ⟨k, rfl⟩ := hI j hj
    simpa only [hQinc] using hq k
  have heq (k : Fin N) (hk : indices k ∈ I) :
      intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha (indices k)
          (Qinc (indices k)) (hQinc_bounds _ hk).1 (hQinc_bounds _ hk).2 =
        intrinsicCapacityData p Θ.carrier Θ.isOpen w.L w.four_lt_L a ha (indices k)
          (q k) (hq k).1 (hq k).2 :=
    trial_datum_congr p Θ w a ha _ (hQinc k) _ _ _ _
  refine ⟨d, rfl, rfl, ⟨I, Qinc, hQinc_bounds, ?_, ?_, ?_⟩, hpast, ?_⟩
  · intro j hj
    obtain ⟨k, rfl⟩ := hI j hj
    exact htail (cast k)
  · intro j hj
    obtain ⟨k, rfl⟩ := hI j hj
    rw [heq k hj]
    simpa only [r, intrinsicRadius, hQinc] using hcap k
  · ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      have hkI : indices k ∈ I := Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
      exact mem_iUnion.mpr ⟨indices k, mem_iUnion.mpr ⟨hkI, by rw [heq k hkI]; exact hk⟩⟩
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      obtain ⟨hjI, hz⟩ := mem_iUnion.mp hj
      obtain ⟨k, rfl⟩ := hI j hjI
      rw [heq k hjI] at hz
      exact mem_iUnion.mpr ⟨k, hz⟩
  · have hz := cylinder_subset_continuation Q hQ
    refine ⟨hz, ?_⟩
    have hopen := (isOpen_cylinder Qlast).preimage
      (continuous_subtype_val (p := (· ∈ continuation d.domain d.bottom)))
    filter_upwards [hopen.mem_nhds (show (⟨0, hz⟩ : continuation d.domain d.bottom) ∈
      Subtype.val ⁻¹' cylinder Qlast from hQlast)] with z hzlast
    exact ⟨hlower z hzlast, ((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl z).2.2⟩

/-- Divergence at every positive reciprocal height gives regularity at the origin. -/
theorem _root_.PParabolic.Coefficient.Internal.structural_sufficiency
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (w : IntrinsicConstants) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hrec : ReceptionAt p A w)
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    (∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries (intrinsicWienerTerm
      hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos
      (1 / (k : ℝ)) (by positivity))) →
    PParabolic.Coefficient.IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ := by
  intro hdiv f
  let f₀ := f ⟨0, hzero⟩
  have hbasis := nhds_basis_Ioo' ⟨⊥, EReal.bot_lt_coe f₀⟩ ⟨⊤, EReal.coe_lt_top f₀⟩
  apply hbasis.tendsto_right_iff.mpr
  intro b hb
  obtain ⟨l, hbl, hlf⟩ := EReal.exists_between_coe_real hb.1
  obtain ⟨r, hfr, hrb⟩ := EReal.exists_between_coe_real hb.2
  have hl := EReal.coe_lt_coe_iff.mp hlf
  have hr := EReal.coe_lt_coe_iff.mp hfr
  let ε := min (f₀ - l) (r - f₀) / 4
  have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)) (by norm_num)
  obtain ⟨k, hk, ρ, τ, M, H₀, hρ, hτ, haε, hclose, hM, haH₀, hmargin⟩ :=
    exists_barrierData Θ hzero f ε hε
  let a := 1 / (k : ℝ)
  have ha : 0 < a := by dsimp only [a]; positivity
  -- The same cylinder, compact support, and height work for both boundary data.
  let H := H₀ + 2 * |f₀|
  have haH : a < H := by linarith only [haH₀, abs_nonneg f₀]
  let Q := barrierCylinder n ρ τ hρ hτ
  have hQzero : (0 : Space n × ℝ) ∈ cylinder Q := by
    change spatialLength (0 : Space n) < ρ ∧ -τ < 0 ∧ 0 < τ
    refine ⟨?_, neg_lt_zero.mpr hτ, hτ⟩
    rw [Analysis.spatialLength_eq_norm, ← HilbertVec.ofVecL_apply, map_zero, norm_zero]
    exact hρ
  have hunion := structural_finite_union hn p hp ν Λ ν₁ w A hrec Θ hzero
    a ha H haH Q hQzero (hdiv k hk)
  obtain ⟨_, d, hQ, hheight, ⟨_, _, _, _, _, hK⟩, hpast, hz, hnear⟩ := hunion.exists
  have hE : d.compactSet ⊆ Θ.carrierᶜ ∩ {z | z.2 < 0} := by
    intro z hzK
    refine ⟨?_, hpast hzK⟩
    rw [hK] at hzK
    obtain ⟨_, hj⟩ := mem_iUnion.mp hzK
    obtain ⟨_, hzj⟩ := mem_iUnion.mp hj
    exact hzj.1
  have hsat : ∀ᶠ z : continuation d.domain d.bottom in comap Subtype.val (𝓝 (0 : Space n × ℝ)),
      d.height - a ≤ compactPotential hn p hp ν Λ ν₁ A d z := by
    rw [hheight, ← nhds_subtype_eq_comap (h := hz)]
    exact hnear.mono (fun _ hz' => hz'.1)
  have hlocal (ξ : frontier Θ.carrier)
      (hξ : ξ.val ∈ closure (cylinder d.toReferenceCylinder)) : |f ξ - f₀| < ε := by
    rw [hQ] at hξ
    exact hclose ξ hξ
  have hjoin : M < f₀ + ε + d.height := by
    rw [hheight]
    linarith only [hmargin, abs_nonneg f₀]
  obtain ⟨hu, hu0⟩ :=
    pastePerronCompetitor hn p hp ν Λ ν₁ A Θ hzero f ε hε d a M ha haε hlocal hM hsat
      ρ τ hρ hτ hQ hE hjoin
  have hlocalNeg (ξ : frontier Θ.carrier)
      (hξ : ξ.val ∈ closure (cylinder d.toReferenceCylinder)) :
      |(-f) ξ - (-f) ⟨0, hzero⟩| < ε := by
    rw [ContinuousMap.neg_apply, ContinuousMap.neg_apply, neg_sub_neg, abs_sub_comm]
    exact hlocal ξ hξ
  have hMNeg : sSup (range (fun ξ : frontier Θ.carrier => |(-f) ξ|)) < M := by
    simpa only [ContinuousMap.neg_apply, abs_neg] using hM
  have hjoinNeg : M < (-f) ⟨0, hzero⟩ + ε + d.height := by
    rw [hheight, ContinuousMap.neg_apply]
    linarith only [hmargin, le_abs_self f₀]
  obtain ⟨hneg, hneg0⟩ :=
    pastePerronCompetitor hn p hp ν Λ ν₁ A Θ hzero (-f) ε hε d a M ha haε hlocalNeg hMNeg hsat
      ρ τ hρ hτ hQ hE hjoinNeg
  let v := upperBarrier d ((-f) ⟨0, hzero⟩ + ε) M (compactPotential hn p hp ν Λ ν₁ A d)
  have hv : (fun z => -v z) ∈ PParabolic.Coefficient.lowerPerronClass p A Θ f := by
    change v ∈ PParabolic.Coefficient.upperPerronClass p A Θ (-f) at hneg
    rcases hneg with ⟨hvsuper, ⟨c, hc⟩, hboundary⟩
    refine ⟨?_, ⟨-c, ?_⟩, ?_⟩
    · change IsSuperparabolic p A Θ.carrier (fun z => - -v z)
      simpa only [neg_neg] using hvsuper
    · intro z hzΘ
      simpa only [EReal.coe_neg] using EReal.neg_le_neg_iff.mpr (hc z hzΘ)
    · intro ξ
      change limsup (-v) (𝓝[Θ.carrier] ξ.val) ≤ (f ξ : EReal)
      rw [EReal.limsup_neg]
      simpa only [ContinuousMap.neg_apply, EReal.coe_neg, neg_neg] using
        EReal.neg_le_neg_iff.mpr (hboundary ξ)
  have hv0 : ∀ᶠ z in 𝓝[Θ.carrier] (0 : Space n × ℝ), (f₀ - ε - a : ℝ) ≤ -v z := by
    have hvalue : -((-f) ⟨0, hzero⟩ + ε + a) = f₀ - ε - a := by
      simp only [ContinuousMap.neg_apply, f₀]
      ring
    exact hneg0.mono (fun _ hz' => by
      simpa only [← EReal.coe_neg, hvalue] using EReal.neg_le_neg_iff.mpr hz')
  have hsqueeze :=
    squeezePerronEnvelopes hn p hp ν Λ ν₁ A Θ hzero f ε hε a haε _ _ hu hv hu0 hv0
  have hεl : ε ≤ (f₀ - l) / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεr : ε ≤ (r - f₀) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hleft : l < f₀ - ε - a := by linarith only [hεl, hε, haε]
  have hright : f₀ + ε + a < r := by linarith only [hεr, hε, haε]
  filter_upwards [hsqueeze] with z hz'
  exact ⟨(hbl.trans (EReal.coe_lt_coe_iff.mpr hleft)).trans_le (hz'.1.trans hz'.2.1),
    hz'.2.2.trans_lt ((EReal.coe_lt_coe_iff.mpr hright).trans hrb)⟩

section

variable {n : ℕ}

/-- Convergence at a positive height gives irregularity at the origin. -/
theorem _root_.PParabolic.Coefficient.Internal.structuralNecessity
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (Ω : PerronDomain n)
    (hzero : 0 ∈ frontier Ω.carrier) (w : IntrinsicConstants) (a : ℝ) (ha : 0 < a)
    (hconv : Summable (PParabolic.Coefficient.intrinsicWienerTerm hn p hp ν Λ ν₁ A
      Ω.carrier Ω.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha)) :
    ¬ PParabolic.Coefficient.IsRegularBoundaryPoint p A Ω ⟨0,hzero⟩ := by
  obtain ⟨B, hBdeg, hBsing, hmajorant⟩ := structural_irregularity_majorant hn p hp ν Λ ν₁ w
  obtain ⟨U, M, R, hR, hU, hbounds, hcontact, z, hz, hzlim, hgap⟩ :=
    hmajorant A Ω hzero a ha hconv
  have hB : 0 < B := by
    rcases (isWienerExponent_iff n p).mp hp with ⟨_, hs⟩ | hd
    · rw [hBsing hs]
      exact zero_lt_one
    · exact zero_lt_one.trans (hBdeg hd)
  let u (y : Space n × ℝ) : ℝ := (U y).toReal
  have hcoe {y : Space n × ℝ} (hy : y ∈ Internal.pastPart Ω) : (u y : EReal) = U y := by
    have hb := hbounds y hy
    exact EReal.coe_toReal (ne_of_lt (hb.2.trans_lt (EReal.coe_lt_top M)))
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hb.1))
  have hus : Coefficient.IsSuperparabolic p A (Internal.pastPart Ω) (fun y => (u y : EReal)) :=
    Internal.superparabolic_congrOn hU (fun _ hy => (hcoe hy).symm)
  have hu₀ : ∀ y ∈ Internal.pastPart Ω, 0 ≤ u y := by
    intro y hy
    rw [← EReal.coe_nonneg, hcoe hy]
    exact (hbounds y hy).1
  have huM : BddAbove (u '' Internal.pastPart Ω) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← EReal.coe_le_coe_iff, hcoe hy]
    exact (hbounds y hy).2
  refine Internal.irregular_from_past_majorant hn p hp ν Λ ν₁ A Ω hzero u hus hu₀ huM
    (a / B) (div_pos ha hB) (Metric.ball 0 R) Metric.isOpen_ball (Metric.mem_ball_self hR) ?_ ?_
  · intro ζ hζR hζt
    have hnegative : IsOpen (Prod.snd ⁻¹' Iio (0 : ℝ) : Set (Space n × ℝ)) :=
      isOpen_Iio.preimage continuous_snd
    have hnhds : 𝓝[Internal.pastPart Ω] ζ.val = 𝓝[Ω.carrier] ζ.val :=
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hnegative.mem_nhds hζt))
    have hfrontier : frontier Ω.carrier ⊆ closure Ω.carrier \ Ω.carrier :=
      Ω.isOpen.frontier_eq.le
    have hfront := hfrontier ζ.property
    have hζpast : ζ.val ∈ frontier (Internal.pastPart Ω) := by
      rw [hus.1.frontier_eq]
      refine ⟨?_, fun hy => hfront.2 hy.1⟩
      rw [mem_closure_iff_nhdsWithin_neBot, hnhds]
      exact mem_closure_iff_nhdsWithin_neBot.mp hfront.1
    have heq : (fun y => (u y : EReal)) =ᶠ[𝓝[Internal.pastPart Ω] ζ.val] U :=
      eventually_mem_nhdsWithin.mono fun _ hy => hcoe hy
    rw [liminf_congr heq]
    exact hcontact ζ.val ⟨⟨hζpast, hζt⟩, hζR⟩
  · refine ⟨fun k => ⟨z k, hz k⟩, hzlim, ?_⟩
    rw [limsup_congr (Eventually.of_forall fun k => hcoe (hz k))]
    exact hgap

end

variable {n : ℕ}

/-- The structural criteria share one reception witness, and the normalized
p-Laplace criteria hold at the exact prototype certificate. -/
theorem _root_.PParabolic.Coefficient.Internal.sharedIntrinsicWitness
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    letI := isWienerStructure_pLaplace_normalized (n := n) p;
    (∃ w : IntrinsicConstants, (p.val < 2 → w.L = 9 * Real.sqrt n) ∧
      (∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A], ReceptionAt p A w) ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        (Coefficient.IsRegularBoundaryPoint p (A) Θ ⟨0,hzero⟩ ↔
          (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos a ha))) ∧
        (Coefficient.IsRegularBoundaryPoint p (A) Θ ⟨0,hzero⟩ ↔
          (∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos (1 / (k : ℝ)) (by positivity)))) ∧
        (∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b), a ≤ b → ∀ j : {j : ℕ // 0 < j},
          intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j ≤
            intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos b hb j)) ∧
    (∃ c : IntrinsicWienerCertificate hn p hp, let w := IntrinsicConstants.ofCertificate c;
      (p.val < 2 → w.L = 8) ∧ ReceptionAt p (pLaplace (n := n) p) w ∧
      ∀ (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        (Coefficient.IsRegularBoundaryPoint p (pLaplace p) Θ ⟨0,hzero⟩ ↔
          (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
              (pLaplace p) Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha))) ∧
        (Coefficient.IsRegularBoundaryPoint p (pLaplace p) Θ ⟨0,hzero⟩ ↔
          (∀ (k : ℕ) (hk : 0 < k), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
              (pLaplace p) Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos
              (1 / (k : ℝ)) (by positivity)))) ∧
        (∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b), a ≤ b → ∀ j : {j : ℕ // 0 < j},
          intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
              (pLaplace p) Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos a ha j ≤
            intrinsicWienerTerm hn p hp 1 1 (fun _ => (2 : ℝ) ^ (2 - p.val))
              (pLaplace p) Θ.carrier Θ.isOpen w.L w.Cstar w.four_lt_L w.Cstar_pos b hb j)) := by
  constructor
  · obtain ⟨w, hsing, hrec, _⟩ := Internal.intrinsicWitnessBinding hn p hp ν Λ ν₁
    refine ⟨w, hsing, hrec, ?_⟩
    intro A inst Θ hzero
    let term (a : ℝ) (ha : 0 < a) :=
      intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
        w.L w.Cstar w.four_lt_L w.Cstar_pos a ha
    have hreciprocal := Internal.intrinsic_reciprocal_height hn p hp ν Λ ν₁ A
      w.L w.Cstar w.four_lt_L w.Cstar_pos Θ.carrier Θ.isOpen
    have hsuff := structural_sufficiency hn p hp ν Λ ν₁ w A (hrec A) Θ hzero
    have hregular : Coefficient.IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
        ∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries (term a ha) := by
      refine ⟨?_, fun h => hsuff (hreciprocal.mp h)⟩
      intro hreg a ha
      have hnonneg (j : {j : ℕ // 0 < j}) : 0 ≤ term a ha j := by
        dsimp only [term, intrinsicWienerTerm]
        apply le_csSup
        · refine ⟨a, ?_⟩
          rintro q (⟨_, hqa, _⟩ | hq)
          · exact hqa
          · rw [Set.mem_singleton_iff.mp hq]
            exact ha.le
        · exact Or.inr rfl
      let e : ℕ ≃ {j : ℕ // 0 < j} := Equiv.pnatEquivNat.symm
      apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => hnonneg (e k))).mp
      intro hsum
      exact structuralNecessity hn p hp ν Λ ν₁ A Θ hzero w a ha
        (e.summable_iff.mp hsum) hreg
    refine ⟨hregular, hregular.trans hreciprocal, ?_⟩
    intro a b ha hb hab
    exact Internal.intrinsic_term_mono_height hn p hp ν Λ ν₁ A
      w.L w.Cstar w.four_lt_L w.Cstar_pos Θ.carrier Θ.isOpen a b ha hab
  · obtain ⟨c⟩ := prototype_certificate_from_separate_providers hn p hp
    exact ⟨c, Internal.prototypeWitnessTransport hn p hp c⟩

/-- The all-height intrinsic Wiener criterion at the shared structural constants. -/
theorem _root_.PParabolic.Coefficient.Internal.intrinsic_assembly {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ w : IntrinsicConstants, (p.val < 2 → w.L = 9 * Real.sqrt n) ∧
      (∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A], ReceptionAt p A w) ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
        (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier),
        PParabolic.Coefficient.IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
          (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
            (intrinsicWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen
              w.L w.Cstar w.four_lt_L w.Cstar_pos a ha)) := by
  obtain ⟨w, hsing, hrec, hcriteria⟩ := (Internal.sharedIntrinsicWitness hn p hp ν Λ ν₁).1
  refine ⟨w, hsing, hrec, ?_⟩
  intro A inst Θ hzero
  exact (hcriteria A Θ hzero).1


/-- The all-height criterion for the prescribed potential Wiener series. -/
theorem _root_.PParabolic.Coefficient.Internal.potential_assembly {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Θ : PerronDomain n) (hzero : (0 : Space n × ℝ) ∈ frontier Θ.carrier) :
    PParabolic.Coefficient.IsRegularBoundaryPoint p A Θ ⟨0, hzero⟩ ↔
      (∀ (a : ℝ) (ha : 0 < a), DivergesWienerSeries
        (potentialWienerTerm hn p hp ν Λ ν₁ A Θ.carrier Θ.isOpen a ha)) := by
  obtain ⟨w, _, hrec, hregular⟩ := intrinsic_assembly hn p hp ν Λ ν₁
  exact (hregular A Θ hzero).trans
    (potential_transfer hn p hp ν Λ ν₁ w A (hrec A) Θ hzero)


end PParabolic.Coefficient.Internal
