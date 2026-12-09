/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Analysis.Topology.ZeroExtension
public import PParabolic.Analysis.EssentialLowerLimit
import PParabolic.Analysis.Geometry.ComparisonTopology
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.BallIndicatorApproximation
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.SliceCutoffs
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OldBoundaryPairing
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.CanonicalPasteAssembly
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.SmoothFuture
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.ExistsUnique
import PParabolic.Boundary.Regular.BarrierCharacterization
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.ObstaclePotential
import PParabolic.FunctionSpaces.Lp.NormConvergence
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.PointwiseContraction
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
import PParabolic.Supersolutions.Comparison.Locality
import PParabolic.Supersolutions.Comparison.TranslationRestriction
import PParabolic.GeneralReference.Obstacle.ObstaclePotentialCharacterization

/-! Proof-specific lower comparison for the capacity added-time slice. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
each continuous lower-cutoff datum has a continuous homogeneous Dirichlet
solution below every genuine mixed-obstacle majorant. This is the cutoff
comparison step before identifying the limit with the fixed raised orbit. -/
theorem lower_comparison_cutoff_dirichlet {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T c a : ℝ}
    (hbT : b < T) (hc : T < c) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : PParabolic.Space n) (ρ : ℝ)
    (hF : PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ ⊆ D.carrier)
    (w : PParabolic.Space n × ℝ → EReal)
    (hw : w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      (PParabolic.GeneralReference.continuation D b)
      (fun z => max (ψ.function z)
        (a * ((PParabolic.HilbertVec.toVec ''
          Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ) ×ˢ
          ({T} : Set ℝ)).indicator (fun _ => (1 : ℝ)) z))) :
    let F : Set (PParabolic.Space n) := PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ
    let μ : Measure (PParabolic.Space n) :=
      PParabolic.FunctionSpaces.spatialMeasure D.carrier
    ∃ (v : PParabolic.Space n × ℝ → ℝ) (χ : ℕ → PParabolic.Space n → ℝ)
      (gfun : ℕ → PParabolic.Space n → ℝ)
      (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
      (hgm : ∀ m, MeasureTheory.MemLp (gfun m) 2 μ),
      (∀ z hz, v z = PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ
        ⟨z, hz⟩) ∧
      ContinuousOn v (PParabolic.GeneralReference.continuation D b) ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b,
        0 ≤ v z ∧ v z ≤ a) ∧
      (∀ m, Continuous (χ m) ∧ ∀ x, 0 ≤ χ m x ∧
        χ m x ≤ F.indicator (fun _ => (1 : ℝ)) x) ∧
      (∀ j x, x ∈ D.carrier →
        gfun j x = v (x,T) + (a - v (x,T)) * χ j x) ∧
      (∀ j x, x ∈ D.carrier → (gfun j x : EReal) ≤ w (x,T)) ∧
      (g : PParabolic.Space n → ℝ) =ᵐ[μ]
        _root_.PParabolic.FunctionSpaces.heightReplacedSlice D v T a F ∧
      Tendsto (fun m => (hgm m).toLp (gfun m)) atTop (𝓝 g) ∧
      ∀ m, ∃ u : PParabolic.Space n × ℝ → ℝ,
        ContinuousOn u (closure D.carrier ×ˢ Icc T c) ∧
        PParabolic.IsWeakSolution p (D.carrier ×ˢ Ioo T c) u ∧
        (∀ x ∈ D.carrier, u (x,T) = gfun m x) ∧
        (∀ x ∈ frontier D.carrier, ∀ t ∈ Icc T c, u (x,t) = 0) ∧
        ∀ z ∈ D.carrier ×ˢ Ioo T c, (u z : EReal) ≤ w z := by
  classical
  let F : Set (PParabolic.Space n) :=
    PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.GeneralReference.continuation D b
  have hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases (PParabolic.isWienerExponent_iff n p).mp hp with h | h
    · exact h.1
    · have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
        nlinarith
      exact hfrac.trans h
  have hp2 : p.val ≠ 2 := by
    rcases (PParabolic.isWienerExponent_iff n p).mp hp with h | h
    · exact ne_of_lt h.2
    · exact ne_of_gt h
  obtain ⟨v, hvcont, hmatch, hvbounds,
      ⟨_hmemT, g, _hgEq, hgfunAE, _hgbounds, _hgoff,
        _ε, _hε, _hstrip, χ, hχdata, _hχmono, _hχlim, _hfrontNull,
        gfun, _hgfuncont, hgfunformula, hcutoffMajorant, hgmData⟩⟩ :=
    _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.lower_cutoffs
      hn p hp D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  obtain ⟨hgm, hlimit⟩ := hgmData
  obtain ⟨v₀, hv₀, _hsuper₀, _hweak₀, hvnonneg₀, hvbound₀,
      _hzero₀, _hstrip₀, _hoff₀⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p hp D b ψ
  have hvSelected : ∀ z : PParabolic.GeneralReference.continuation D b,
      (v z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z := by
    have hselected :
        (fun z : PParabolic.GeneralReference.continuation D b => v z.val) =
          PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ := by
      funext z
      exact hmatch z.val z.property
    exact (PParabolic.GeneralReference.obstaclePotential_characterization
      hn p hp D b ψ (fun z => v z.val)).mpr hselected
  have hvEq (z : PParabolic.GeneralReference.continuation D b) :
      v z.val = v₀ z.val := by
    apply EReal.coe_injective
    exact (hvSelected z).trans (hv₀ z).symm
  have hvbounds' (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.GeneralReference.continuation D b) :
      0 ≤ v z ∧ v z ≤ a := by
    rw [hvEq ⟨z, hz⟩]
    exact ⟨hvnonneg₀ z hz, hvbound₀ a hψa z hz⟩
  obtain ⟨hextCont, hfrontZero, hcap, _hApprox⟩ :=
    _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.canonical_glue_old_boundary
      hn p hp D (b := b) (T := T) (c := c) (a := a) hbT hc ha ψ v
      (fun z => hmatch z.val z.property) hvcont hvbounds'
  let eT : PParabolic.Space n → ℝ := fun x =>
    if x ∈ D.carrier then v (x,T) else 0
  have heTcontOn : ContinuousOn eT (closure D.carrier) := by
    apply hextCont.comp (continuousOn_id.prodMk continuousOn_const)
    intro x hx
    exact ⟨hx, ⟨le_rfl, hc.le⟩⟩
  have heTfront : ∀ x ∈ frontier D.carrier, eT x = 0 := by
    intro x hx
    exact hfrontZero x hx T ⟨le_rfl, hc.le⟩
  have heTcont : Continuous eT := by
    have hpw : Continuous (D.carrier.piecewise eT (fun _ => 0)) :=
      continuous_piecewise heTfront heTcontOn continuousOn_const
    have heq : D.carrier.piecewise eT (fun _ => 0) = eT := by
      funext x
      by_cases hx : x ∈ D.carrier <;> simp [eT, hx, Set.piecewise]
    rw [heq] at hpw
    exact hpw
  have heTbounds (x : PParabolic.Space n) : 0 ≤ eT x ∧ eT x ≤ a := by
    by_cases hx : x ∈ D.carrier
    · simpa [eT, hx] using hcap x
    · simp [eT, hx, ha]
  have hχbounds (j : ℕ) (x : PParabolic.Space n) :
      0 ≤ χ j x ∧ χ j x ≤ 1 := by
    have h := (hχdata j).2 x
    have hFone : F.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
      by_cases hx : x ∈ F <;> simp [hx]
    exact ⟨h.1, h.2.trans hFone⟩
  refine ⟨v, χ, gfun, g, hgm, hmatch, hvcont, hvbounds', hχdata,
    hgfunformula, ?_, hgfunAE, hlimit, ?_⟩
  · intro j x hx
    exact hcutoffMajorant w hw j x hx
  intro m
  let q : PParabolic.Space n → ℝ := fun x =>
    eT x + (a - eT x) * χ m x
  have hqcont : Continuous q := by
    exact heTcont.add ((continuous_const.sub heTcont).mul (hχdata m).1)
  have hqbounds (x : PParabolic.Space n) : 0 ≤ q x ∧ q x ≤ a := by
    have he := heTbounds x
    have hχ := hχbounds m x
    constructor
    · have hmul : 0 ≤ (a - eT x) * χ m x :=
        mul_nonneg (sub_nonneg.mpr he.2) hχ.1
      linarith
    · calc
        eT x + (a - eT x) * χ m x ≤ eT x + (a - eT x) * 1 :=
          by
            simpa [add_comm] using
              (add_le_add_right
                (mul_le_mul_of_nonneg_left hχ.2 (sub_nonneg.mpr he.2)) (eT x))
        _ = a := by ring
  have hqfront : ∀ x ∈ frontier D.carrier, q x = 0 := by
    intro x hx
    have hxD : x ∉ D.carrier := by
      rw [D.geometry.1.frontier_eq] at hx
      exact hx.2
    have hxF : x ∉ F := fun h => hxD (hF h)
    have hχzero : χ m x = 0 := by
      have hχ := hχbounds m x
      have hle := (hχdata m).2 x |>.2
      have hFzero : F.indicator (fun _ => (1 : ℝ)) x = 0 := by simp [hxF]
      rw [hFzero] at hle
      linarith
    simp [q, eT, hxD, hχzero]
  have hqagree (x : PParabolic.Space n) (hx : x ∈ D.carrier) :
      q x = gfun m x := by
    rw [hgfunformula m x hx]
    simp [q, eT, hx]

  let K : Set (PParabolic.Space n × ℝ) :=
    closure D.carrier ×ˢ Icc T c
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure D.carrier ×ˢ ({T} : Set ℝ)) ∪
      (frontier D.carrier ×ˢ Icc T c)
  let boundaryData : P → ℝ := fun z => q z.val.1
  have hboundaryContinuous : Continuous boundaryData :=
    hqcont.comp (continuous_fst.comp continuous_subtype_val)
  obtain ⟨H, hH⟩ :=
    (PParabolic.existsUnique_continuous_dirichlet_lipschitzCylinder
      hn p hpLow hp2 D.carrier D.geometry.1 D.geometry.2.1
      D.geometry.2.2.1 D.geometry.2.2.2 (a := T) (b := c) hc
      boundaryData hboundaryContinuous).exists
  rcases hH with ⟨hHboundary, u, hweak, hHrep⟩
  have hucont : ContinuousOn u K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun z : K => u z.val)
    have heq : (fun z : K => u z.val) = H := by
      funext z
      exact hHrep z
    rw [heq]
    exact H.continuous
  have huInitial (x : PParabolic.Space n) (hx : x ∈ closure D.carrier) :
      u (x,T) = q x := by
    let zK : K := ⟨(x,T), ⟨hx, ⟨le_rfl, hc.le⟩⟩⟩
    have hzP : ((x,T) : PParabolic.Space n × ℝ) ∈ P :=
      Or.inl ⟨hx, rfl⟩
    calc
      u (x,T) = H zK := hHrep zK
      _ = boundaryData ⟨(x,T), hzP⟩ := hHboundary zK hzP
      _ = q x := rfl
  have huSide (x : PParabolic.Space n) (hx : x ∈ frontier D.carrier)
      (t : ℝ) (ht : t ∈ Icc T c) : u (x,t) = 0 := by
    let zK : K := ⟨(x,t), ⟨frontier_subset_closure hx, ht⟩⟩
    have hzP : ((x,t) : PParabolic.Space n × ℝ) ∈ P :=
      Or.inr ⟨hx, ht⟩
    calc
      u (x,t) = H zK := hHrep zK
      _ = boundaryData ⟨(x,t), hzP⟩ := hHboundary zK hzP
      _ = 0 := by
        change q x = 0
        exact hqfront x hx
  let Z : Set (PParabolic.Space n × ℝ) :=
    D.carrier ×ˢ Ioo T c
  have hZopen : IsOpen Z := D.geometry.1.prod isOpen_Ioo
  have hZK : Z ⊆ K := by
    rintro ⟨x,t⟩ ⟨hx, ht, ht'⟩
    exact ⟨subset_closure hx, ht.le, ht'.le⟩
  have hZOmega : Z ⊆ Ω := by
    rintro ⟨x,t⟩ ⟨hx, ht, _⟩
    exact ⟨hx, lt_trans hbT ht⟩
  have hwZ : PParabolic.IsSuperparabolic p Z w :=
    _root_.PParabolic.IsSuperparabolic.restrict_open
      hw.1 hZopen hZOmega
  have huSub : PParabolic.IsSubparabolic p Z (fun z => (u z : EReal)) := by
    have hweakSub : PParabolic.IsWeakSubsolution p Z u := by
      rcases hweak with ⟨hloc, G, hG, heq⟩
      exact ⟨hloc, G, hG, fun φ hφ => (heq φ).le⟩
    exact PParabolic.Boundary.Internal.Comparison.continuous_weak_subsolution_is_subparabolic
      hn p Z hZopen u (hucont.mono hZK) hweakSub
  let uE : PParabolic.Space n × ℝ → EReal := fun z => (u z : EReal)
  have huEusc : UpperSemicontinuousOn uE K :=
    (continuous_coe_real_ereal.comp_continuousOn hucont).upperSemicontinuousOn
  have hbound : ∀ ζ ∈ frontier Z, ζ.2 < c →
      ⊥ < Filter.liminf w (𝓝[Z] ζ) ∧
      Filter.limsup uE (𝓝[Z] ζ) < ⊤ ∧
      Filter.limsup uE (𝓝[Z] ζ) ≤ Filter.liminf w (𝓝[Z] ζ) := by
    intro ζ hζ hζc
    have hζK : ζ ∈ K := by
      have hcl : closure Z = K := by
        dsimp [Z, K]
        rw [closure_prod_eq, closure_Ioo hc.ne]
      rw [hZopen.frontier_eq] at hζ
      have hzcl : ζ ∈ closure Z := hζ.1
      rw [hcl] at hzcl
      exact hzcl
    have htimeLo : T ≤ ζ.2 := hζK.2.1
    have hxcl : ζ.1 ∈ closure D.carrier := hζK.1
    have huLimsup : Filter.limsup uE (𝓝[Z] ζ) ≤ uE ζ :=
      upperSemicontinuousWithinAt_iff_limsup_le.mp
        ((huEusc ζ hζK).mono hZK)
    have huFinite : Filter.limsup uE (𝓝[Z] ζ) < ⊤ :=
      huLimsup.trans_lt (EReal.coe_lt_top (u ζ))
    have hwNonneg : ∀ᶠ y in 𝓝[Z] ζ, (0 : EReal) ≤ w y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hw.2 y (hZOmega hy)).1
    have hzeroLim : (0 : EReal) ≤ Filter.liminf w (𝓝[Z] ζ) :=
      Filter.le_liminf_of_le (by isBoundedDefault) hwNonneg
    have huBoundary : uE ζ ≤ Filter.liminf w (𝓝[Z] ζ) := by
      by_cases ht : ζ.2 = T
      · have hzeta : ζ = (ζ.1, T) := Prod.ext rfl ht
        have hfilter : 𝓝[Z] ζ = 𝓝[Z] (ζ.1,T) :=
          congrArg (fun y : PParabolic.Space n × ℝ => 𝓝[Z] y) hzeta
        have hzeroLim' := hzeroLim
        rw [hfilter] at hzeroLim'
        rw [hzeta]
        by_cases hx : ζ.1 ∈ D.carrier
        · have hinit : (u (ζ.1,T) : EReal) ≤ w (ζ.1,T) := by
            rw [huInitial ζ.1 (subset_closure hx), hqagree ζ.1 hx]
            exact hcutoffMajorant w hw m ζ.1 hx
          apply le_of_forall_lt_imp_le_of_dense
          intro r hr
          have hrw : r < w (ζ.1,T) := lt_of_lt_of_le hr hinit
          have hls := hw.1.1 (ζ.1,T) ⟨hx, hbT⟩ r hrw
          have hev : ∀ᶠ y in 𝓝[Z] (ζ.1,T), r < w y :=
            hls.filter_mono (nhdsWithin_mono (ζ.1,T) hZOmega)
          exact Filter.le_liminf_of_le (by isBoundedDefault)
            (hev.mono fun _ hy => hy.le)
        · have hfront : ζ.1 ∈ frontier D.carrier := by
            rw [D.geometry.1.frontier_eq]
            exact ⟨hxcl, hx⟩
          have huzero : u (ζ.1,T) = 0 := huSide ζ.1 hfront T ⟨le_rfl, hc.le⟩
          simpa [uE, huzero] using hzeroLim'
      · have htl : T < ζ.2 := lt_of_le_of_ne htimeLo (Ne.symm ht)
        have hx : ζ.1 ∉ D.carrier := by
          intro hx
          have hz : ζ ∈ Z := by
            change ζ.1 ∈ D.carrier ∧ ζ.2 ∈ Ioo T c
            exact ⟨hx, ⟨htl, hζc⟩⟩
          have hzInt : ζ ∈ interior Z := by
            rw [hZopen.interior_eq]
            exact hz
          exact hζ.2 hzInt
        have hfront : ζ.1 ∈ frontier D.carrier := by
          rw [D.geometry.1.frontier_eq]
          exact ⟨hxcl, hx⟩
        have huzero : u ζ = 0 := huSide ζ.1 hfront ζ.2 ⟨htimeLo, hζc.le⟩
        simpa [uE, huzero] using hzeroLim
    have hpos : ⊥ < Filter.liminf w (𝓝[Z] ζ) := by
      have huNonneg : (0 : EReal) ≤ uE ζ := by
        by_cases ht : ζ.2 = T
        · have hzeta : ζ = (ζ.1, T) := Prod.ext rfl ht
          rw [hzeta]
          change (0 : EReal) ≤ (u (ζ.1,T) : EReal)
          rw [huInitial ζ.1 hxcl]
          exact EReal.coe_le_coe_iff.mpr (hqbounds ζ.1).1
        · have htl : T < ζ.2 := lt_of_le_of_ne htimeLo (Ne.symm ht)
          have hx : ζ.1 ∉ D.carrier := by
            intro hx
            have hz : ζ ∈ Z := by
              change ζ.1 ∈ D.carrier ∧ ζ.2 ∈ Ioo T c
              exact ⟨hx, ⟨htl, hζc⟩⟩
            have hzInt : ζ ∈ interior Z := by
              rw [hZopen.interior_eq]
              exact hz
            exact hζ.2 hzInt
          have hfront : ζ.1 ∈ frontier D.carrier := by
            rw [D.geometry.1.frontier_eq]
            exact ⟨hxcl, hx⟩
          have huzero : u ζ = 0 := huSide ζ.1 hfront ζ.2 ⟨htimeLo, hζc.le⟩
          change (0 : EReal) ≤ (u ζ : EReal)
          rw [huzero]
          exact le_rfl
      exact (EReal.bot_lt_coe 0).trans_le (huNonneg.trans huBoundary)
    exact ⟨hpos, huFinite, huLimsup.trans huBoundary⟩
  have hcmp :=
    PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source
      hn p ((PParabolic.isWienerExponent_iff n p).mp hp) Z hZopen
      (Bornology.IsBounded.prod D.geometry.2.2.1 (Metric.isBounded_Ioo T c))
      w uE hwZ huSub c hbound
  refine ⟨u, hucont, hweak, ?_, huSide, ?_⟩
  · intro x hx
    rw [huInitial x (subset_closure hx), hqagree x hx]
  · intro z hz
    exact hcmp z hz hz.2.2

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
for locally bounded superparabolic functions, almost everywhere order lifts to
pointwise order through their literal canonical essential lower limits. -/

private theorem lower_cutoff_dirichlet_semigroup_sections {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T c a : ℝ}
    (hbT : b < T) (hc : T < c) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (x₀ : PParabolic.Space n) (ρ : ℝ)
    (hF : PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ ⊆ D.carrier)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hvmatch : ∀ z hz, v z = PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ
      ⟨z, hz⟩)
    (hvcont : ContinuousOn v (PParabolic.GeneralReference.continuation D b))
    (hvbounds : ∀ z ∈ PParabolic.GeneralReference.continuation D b,
      0 ≤ v z ∧ v z ≤ a)
    (χ : ℕ → PParabolic.Space n → ℝ)
    (hχdata : ∀ m, Continuous (χ m) ∧ ∀ x,
      0 ≤ χ m x ∧ χ m x ≤ (PParabolic.HilbertVec.toVec ''
        Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ).indicator
          (fun _ => (1 : ℝ)) x)
    (gfun : ℕ → PParabolic.Space n → ℝ)
    (hgformula : ∀ m x, x ∈ D.carrier →
      gfun m x = v (x,T) + (a - v (x,T)) * χ m x)
    (m : ℕ) (hgm : MeasureTheory.MemLp (gfun m) 2
      (PParabolic.FunctionSpaces.spatialMeasure D.carrier))
    (u : PParabolic.Space n × ℝ → ℝ)
    (hucont : ContinuousOn u (closure D.carrier ×ˢ Set.Icc T c))
    (hweak : PParabolic.IsWeakSolution p (D.carrier ×ˢ Set.Ioo T c) u)
    (huinitial : ∀ x ∈ D.carrier, u (x,T) = gfun m x)
    (huside : ∀ x ∈ frontier D.carrier, ∀ t ∈ Set.Icc T c, u (x,t) = 0) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime T c,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨t.val - T, sub_nonneg.mpr t.property.1⟩ (hgm.toLp (gfun m)) := by
  classical
  let μ : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let F : Set (PParabolic.Space n) := PParabolic.HilbertVec.toVec ''
    Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ
  let eT : PParabolic.Space n → ℝ := fun x =>
    if x ∈ D.carrier then v (x,T) else 0
  obtain ⟨hextCont, hfrontZero, hcap, happ⟩ :=
    _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.canonical_glue_old_boundary
      hn p hp D (b := b) (T := T) (c := c) (a := a) hbT hc ha ψ v
      (fun z => hvmatch z.val z.property) hvcont hvbounds
  have heTcontOn : ContinuousOn eT (closure D.carrier) := by
    apply hextCont.comp (continuousOn_id.prodMk continuousOn_const)
    intro x hx
    exact ⟨hx, ⟨le_rfl, hc.le⟩⟩
  have heTfront : ∀ x ∈ frontier D.carrier, eT x = 0 := by
    intro x hx
    exact hfrontZero x hx T ⟨le_rfl, hc.le⟩
  have heTcont : Continuous eT := by
    have hpw : Continuous (D.carrier.piecewise eT (fun _ => 0)) :=
      continuous_piecewise heTfront heTcontOn continuousOn_const
    have heq : D.carrier.piecewise eT (fun _ => 0) = eT := by
      funext x
      by_cases hx : x ∈ D.carrier <;> simp [eT, hx, Set.piecewise]
    rw [heq] at hpw
    exact hpw
  have hFcompact : IsCompact F := by
    dsimp [F]
    exact (isCompact_closedBall (PParabolic.HilbertVec.ofVec x₀) ρ).image
      (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hFclosed : IsClosed F := hFcompact.isClosed
  obtain ⟨δF, hδF, hFthick⟩ :=
    hFcompact.exists_cthickening_subset_open D.geometry.1 hF
  let L : Set (PParabolic.Space n) := Metric.cthickening δF F
  have hLcompact : IsCompact L := by
    dsimp [L]
    exact hFcompact.cthickening
  have hFinterior : F ⊆ interior L := by
    dsimp [L]
    exact (Metric.self_subset_thickening hδF F).trans
      (Metric.thickening_subset_interior_cthickening δF F)
  have hLsubset : L ⊆ D.carrier := hFthick
  have hχsupport : Function.support (χ m) ⊆ F := by
    intro x hx
    by_contra hxF
    have hχle := ((hχdata m).2 x).2
    have hχge := ((hχdata m).2 x).1
    have hχzero : χ m x = 0 := by
      apply le_antisymm
      · simpa [F, hxF] using hχle
      · exact hχge
    exact (Function.mem_support.mp hx) hχzero
  have hχtsupport : tsupport (χ m) ⊆ F := by
    change closure (Function.support (χ m)) ⊆ F
    exact closure_minimal hχsupport hFclosed
  let B : PParabolic.Space n → ℝ := fun x => (a - eT x) * χ m x
  have hBcont : Continuous B := by
    dsimp [B]
    exact (continuous_const.sub heTcont).mul (hχdata m).1
  have hBnonneg (x : PParabolic.Space n) : 0 ≤ B x := by
    dsimp [B]
    exact mul_nonneg (sub_nonneg.mpr (hcap x).2) ((hχdata m).2 x).1
  have hBbound (x : PParabolic.Space n) : B x ≤ a := by
    have hχle1 : χ m x ≤ 1 := by
      by_cases hx : x ∈ F
      · simpa [F, Set.indicator_of_mem hx] using ((hχdata m).2 x).2
      · have hχzero : χ m x = 0 := by
          by_contra hne
          have hxSupp : x ∈ Function.support (χ m) := Function.mem_support.mpr hne
          exact hx (hχsupport hxSupp)
        rw [hχzero]
        linarith [ha]
    have hfac : 0 ≤ a - eT x ∧ a - eT x ≤ a := by
      constructor
      · exact sub_nonneg.mpr (hcap x).2
      · exact sub_le_self a (hcap x).1
    dsimp [B]
    calc
      (a - eT x) * χ m x ≤ (a - eT x) * 1 :=
        mul_le_mul_of_nonneg_left hχle1 hfac.1
      _ = a - eT x := by rw [mul_one]
      _ ≤ a := sub_le_self a (hcap x).1
  have hBsupport : Function.support B ⊆ F := by
    intro x hx
    by_contra hxF
    have hχzero : χ m x = 0 := by
      by_contra hne
      exact hxF (hχtsupport ((subset_tsupport (χ m)) (Function.mem_support.mpr hne)))
    exact (Function.mem_support.mp hx) (by simp [B, hχzero])
  have hBcompact : HasCompactSupport B :=
    HasCompactSupport.of_support_subset_isCompact hFcompact hBsupport
  have hBtsupport : tsupport B ⊆ F := by
    change closure (Function.support B) ⊆ F
    exact closure_minimal hBsupport hFclosed
  have hgfun_eq (x : PParabolic.Space n) (hx : x ∈ D.carrier) :
      gfun m x = eT x + B x := by
    rw [hgformula m x hx]
    simp [eT, B, hx]
  have hgfun_zero_outside (x : PParabolic.Space n) (hx : x ∉ D.carrier) :
      eT x + B x = 0 := by
    have hxF : x ∉ F := fun h => hx (hF h)
    have hχzero : χ m x = 0 := by
      by_contra hne
      exact hxF (hχtsupport ((subset_tsupport (χ m)) (Function.mem_support.mpr hne)))
    simp [eT, B, hx, hχzero]
  have hDcompact : IsCompact (closure D.carrier) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, D.geometry.2.2.1.closure⟩
  let K : Set (PParabolic.Space n × ℝ) := closure D.carrier ×ˢ Set.Icc T c
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact hDcompact.prod isCompact_Icc
  obtain ⟨Cu, hCu⟩ := hKcompact.exists_bound_of_continuousOn hucont.norm
  let Cu' : ℝ := max Cu 0
  have huBound (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : |u z| ≤ Cu' := by
    have h := hCu z hz
    dsimp [Cu']
    rw [Real.norm_eq_abs] at h
    have h' : |u z| ≤ Cu := by simpa using h
    exact h'.trans (le_max_left _ _)
  have hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI : IsFiniteMeasure μ := hμfinite
  let Kμ : ℝ :=
    (MeasureTheory.measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hKμ : 0 ≤ Kμ := by positivity
  have hpRange := (PParabolic.isWienerExponent_iff n p).mp hp
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlo₂ : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 :=
    (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have hpLower : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val :=
    hpRange.elim And.left (hlo₂.trans ·)
  have hpNeTwo : p.val ≠ 2 := hpRange.elim (fun h => ne_of_lt h.2) ne_of_gt
  intro t
  let τ : Set.Ici (0 : ℝ) := ⟨t.val - T, sub_nonneg.mpr t.property.1⟩
  let uSlice : PParabolic.Space n → ℝ := fun x => u (x,t.val)
  have huSliceCont : ContinuousOn uSlice D.carrier := by
    exact hucont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
      ⟨subset_closure hx, ⟨t.property.1, t.property.2⟩⟩
  have huSliceMem : MeasureTheory.MemLp uSlice 2 μ := by
    apply MeasureTheory.MemLp.of_bound
      (huSliceCont.aestronglyMeasurable D.geometry.1.measurableSet) Cu'
    filter_upwards [MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet] with x hx
    exact huBound (x,t.val) ⟨subset_closure hx, t.property.1, t.property.2⟩
  let uClass : PParabolic.FunctionSpaces.ValueLp D.carrier := huSliceMem.toLp uSlice
  have heqClass : uClass =
      _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ (hgm.toLp (gfun m)) := by
    by_contra hneq
    have hpositive : 0 < ‖uClass -
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
          (hgm.toLp (gfun m))‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
    let ε : ℝ := ‖uClass -
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
          (hgm.toLp (gfun m))‖ / (4 * (Kμ + 1))
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨d, hd, hdcompact, hdsupport, hdbounds⟩ := happ (ε / 2) (half_pos hε)
    obtain ⟨β, hβ, hβcompact, hβsupport, hβnonneg, hβerr⟩ :=
      PParabolic.Analysis.Internal.exists_nonneg_smooth_approximation_in_compact
        hBcont hBcompact hBnonneg hLcompact (hBtsupport.trans hFinterior)
        (half_pos hε)
    let dsum : PParabolic.Space n → ℝ := fun x => d x + β x
    have hdsumContDiff : ContDiff ℝ (⊤ : ℕ∞) dsum := by
      dsimp [dsum]
      exact hd.add hβ
    have hdsumCompact : HasCompactSupport dsum := by
      dsimp [dsum]
      exact hdcompact.add hβcompact
    have hdsumSupport : tsupport dsum ⊆ D.carrier := by
      dsimp [dsum]
      exact (tsupport_add d β).trans (union_subset hdsupport (hβsupport.trans hLsubset))
    have hdsumNonneg (x : PParabolic.Space n) : 0 ≤ dsum x :=
      add_nonneg (hdbounds x).1 (hβnonneg x)
    have hβbound (x : PParabolic.Space n) : β x ≤ a + ε / 2 := by
      have herr := (abs_le.mp (hβerr x)).2
      linarith [hBbound x]
    have hdsumBound (x : PParabolic.Space n) : dsum x ≤ 2 * a + ε := by
      dsimp [dsum]
      linarith [(hdbounds x).2.1, hβbound x]
    have hdsumApprox (x : PParabolic.Space n) :
        |dsum x - (eT x + B x)| ≤ ε := by
      dsimp [dsum]
      calc
        |d x + β x - (eT x + B x)| = |(d x - eT x) + (β x - B x)| := by
          congr 1
          ring
        _ ≤ |d x - eT x| + |β x - B x| := abs_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (hdbounds x).2.2 (hβerr x)
        _ = ε := by ring
    have hM : 0 ≤ 2 * a + ε := by positivity
    obtain ⟨w, hwcont, hwweak, _hwsub, hwinit, hwfront, _hwcap, hwsections⟩ :=
      _root_.PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_smooth_future
        hn p hp D T c hc dsum hdsumContDiff hdsumCompact hdsumSupport
        (2 * a + ε) hM hdsumNonneg hdsumBound
    have hinitialLateral : ∀ z ∈ (closure D.carrier ×ˢ ({T} : Set ℝ)) ∪
        (frontier D.carrier ×ˢ Set.Icc T c), |u z - w z| ≤ ε := by
      intro z hz
      rcases hz with hz | hz
      · rcases z with ⟨x,t0⟩
        have ht : t0 = T := by simpa using hz.2
        subst t0
        by_cases hx : x ∈ D.carrier
        · rw [huinitial x hx, hwinit x (subset_closure hx), hgfun_eq x hx]
          exact (abs_sub_comm _ _).trans_le (hdsumApprox x)
        · have hxfront : x ∈ frontier D.carrier := by
            rw [D.geometry.1.frontier_eq]
            exact ⟨hz.1, hx⟩
          have huzero := huside x hxfront T ⟨le_rfl, hc.le⟩
          have hwzero := hwfront x hxfront T ⟨le_rfl, hc.le⟩
          rw [huzero, hwzero]
          simpa using hε.le
      · rcases z with ⟨x,t0⟩
        rw [huside x hz.1 t0 hz.2, hwfront x hz.1 t0 hz.2]
        simpa using hε.le
    have hcmp :=
      PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction
        hn p hpLower hpNeTwo D.carrier D.geometry.1 D.geometry.2.1
        D.geometry.2.2.1 D.geometry.2.2.2 T c hc u w hucont hwcont hweak hwweak ε
        hinitialLateral
    have hwSliceCont : ContinuousOn (fun x => w (x,t.val)) D.carrier := by
      exact hwcont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx => ⟨subset_closure hx, ⟨t.property.1, t.property.2⟩⟩
    have hwSliceMem : MeasureTheory.MemLp (fun x => w (x,t.val)) 2 μ := by
      apply MeasureTheory.MemLp.of_bound
        (hwSliceCont.aestronglyMeasurable D.geometry.1.measurableSet) (2 * a + ε)
      filter_upwards [MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet] with x hx
      have hb := _hwcap (x,t.val) ⟨subset_closure hx, t.property.1, t.property.2⟩
      exact abs_le.mpr ⟨by linarith [hM, hb.1], hb.2⟩
    let wClass : PParabolic.FunctionSpaces.ValueLp D.carrier :=
      hwSliceMem.toLp (fun x => w (x,t.val))
    have hfirstAE : ∀ᵐ x ∂μ, ‖(uClass - wClass) x‖ ≤ ε := by
      filter_upwards [Lp.coeFn_sub uClass wClass, huSliceMem.coeFn_toLp,
        hwSliceMem.coeFn_toLp, ae_restrict_mem D.geometry.1.measurableSet]
        with x hsub hux hwx hx
      have hpoint := hcmp (x,t.val) ⟨subset_closure hx, t.property.1, t.property.2⟩
      calc
        ‖(uClass - wClass) x‖ = |uSlice x - w (x,t.val)| := by
          rw [hsub, Real.norm_eq_abs]
          change |uClass x - wClass x| = |uSlice x - w (x,t.val)|
          rw [hux, hwx]
        _ ≤ ε := by simpa [uSlice] using hpoint
    have hfirstNorm : ‖uClass - wClass‖ ≤ Kμ * ε := by
      have h := Lp.norm_le_of_ae_bound (μ := μ) (p := (2 : ℝ≥0∞))
        (f := uClass - wClass) (le_of_lt hε) hfirstAE
      simpa [Kμ] using h
    let dmem : MeasureTheory.MemLp dsum 2 μ :=
      (hdsumContDiff.continuous.memLp_of_hasCompactSupport hdsumCompact).restrict _
    let dClass : PParabolic.FunctionSpaces.ValueLp D.carrier := dmem.toLp dsum
    have hdAE : ∀ᵐ x ∂μ, ‖(dClass - hgm.toLp (gfun m)) x‖ ≤ ε := by
      filter_upwards [Lp.coeFn_sub dClass (hgm.toLp (gfun m)), dmem.coeFn_toLp,
        hgm.coeFn_toLp, ae_restrict_mem D.geometry.1.measurableSet]
        with x hsub hdx hgx hx
      have happrox := hdsumApprox x
      calc
        ‖(dClass - hgm.toLp (gfun m)) x‖ = |dsum x - gfun m x| := by
          rw [hsub, Real.norm_eq_abs]
          change |dClass x - (hgm.toLp (gfun m)) x| = |dsum x - gfun m x|
          rw [hdx, hgx]
        _ = |dsum x - (eT x + B x)| := by rw [hgfun_eq x hx]
        _ ≤ ε := happrox
    have hdNorm : ‖dClass - hgm.toLp (gfun m)‖ ≤ Kμ * ε := by
      have h := Lp.norm_le_of_ae_bound (μ := μ) (p := (2 : ℝ≥0∞))
        (f := dClass - hgm.toLp (gfun m)) (le_of_lt hε) hdAE
      simpa [Kμ] using h
    have hsection := hwsections t
    have hsection' : (fun x => w (x,t.val)) =ᵐ[μ]
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ dClass := by
      simpa [μ, τ, dClass, dmem,
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup,
        _root_.PParabolic.Equation.Evolution.homogeneousPath,
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup,
        _root_.PParabolic.Equation.Evolution.homogeneousPath] using hsection
    have hwClassEq : wClass =
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ dClass := by
      apply Lp.ext
      exact hwSliceMem.coeFn_toLp.trans hsection'
    have hcontract := _root_.PParabolic.Equation.Evolution.norm_homogeneousSemigroup_sub_le
      hn p hp D T τ dClass (hgm.toLp (gfun m))
    have htwoTerm : ‖uClass -
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
          (hgm.toLp (gfun m))‖ ≤ 2 * Kμ * ε := by
      calc
        _ = ‖(uClass - wClass) +
            (wClass - _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
              (hgm.toLp (gfun m)))‖ := by congr 1; abel
        _ ≤ ‖uClass - wClass‖ +
            ‖wClass - _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
              (hgm.toLp (gfun m))‖ := norm_add_le _ _
        _ = ‖uClass - wClass‖ +
            ‖_root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ dClass -
              _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
                (hgm.toLp (gfun m))‖ := by rw [hwClassEq]
        _ ≤ Kμ * ε + ‖dClass - hgm.toLp (gfun m)‖ :=
          add_le_add hfirstNorm hcontract
        _ ≤ Kμ * ε + Kμ * ε := add_le_add le_rfl hdNorm
        _ = 2 * Kμ * ε := by ring
    have hden : 0 < 4 * (Kμ + 1) := by positivity
    have hfrac : 2 * Kμ / (4 * (Kμ + 1)) < 1 := by
      apply (div_lt_one hden).2
      nlinarith [hKμ]
    have hstrict : 2 * Kμ * ε <
        ‖uClass - _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
          (hgm.toLp (gfun m))‖ := by
      rw [show ε = ‖uClass - _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
          (hgm.toLp (gfun m))‖ / (4 * (Kμ + 1)) from rfl]
      rw [show 2 * Kμ * (‖uClass - _root_.PParabolic.Equation.Evolution.homogeneousSemigroup
          hn p hp D T τ (hgm.toLp (gfun m))‖ / (4 * (Kμ + 1))) =
          ‖uClass - _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
            (hgm.toLp (gfun m))‖ * (2 * Kμ / (4 * (Kμ + 1))) by ring]
      calc
        _ < ‖uClass - _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
            (hgm.toLp (gfun m))‖ * 1 :=
          mul_lt_mul_of_pos_left hfrac hpositive
        _ = _ := by ring
    exact (not_lt_of_ge htwoTerm hstrict).elim
  have hclassAE : uSlice =ᵐ[μ]
      _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ (hgm.toLp (gfun m)) :=
    huSliceMem.coeFn_toLp.symm.trans (Lp.ext_iff.mp heqClass)
  exact hclassAE



private theorem lower_comparison_future_section {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T c a : ℝ}
    (hbT : b < T) (hc : T < c) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (x₀ : PParabolic.Space n) (ρ : ℝ)
    (hF : PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ ⊆ D.carrier)
    (w : PParabolic.Space n × ℝ → EReal)
    (vCut : PParabolic.Space n × ℝ → ℝ)
    (hvCut : ∀ z hz, vCut z =
      PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ ⟨z, hz⟩)
    (hvCutCont : ContinuousOn vCut (PParabolic.GeneralReference.continuation D b))
    (hvCutBounds : ∀ z ∈ PParabolic.GeneralReference.continuation D b,
      0 ≤ vCut z ∧ vCut z ≤ a)
    (χ : ℕ → PParabolic.Space n → ℝ)
    (hχdata : ∀ m, Continuous (χ m) ∧ ∀ x,
      0 ≤ χ m x ∧ χ m x ≤ (PParabolic.HilbertVec.toVec ''
        Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ).indicator
          (fun _ => (1 : ℝ)) x)
    (gfun : ℕ → PParabolic.Space n → ℝ)
    (hgformula : ∀ m x, x ∈ D.carrier →
      gfun m x = vCut (x,T) + (a - vCut (x,T)) * χ m x)
    (gCut : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgm : ∀ m, MeasureTheory.MemLp (gfun m) 2
      (PParabolic.FunctionSpaces.spatialMeasure D.carrier))
    (hgCut : (gCut : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        _root_.PParabolic.FunctionSpaces.heightReplacedSlice D vCut T a
          (PParabolic.HilbertVec.toVec ''
            Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ))
    (hgmLimit : Tendsto (fun m => (hgm m).toLp (gfun m)) atTop (𝓝 gCut))
    (hsolutions : ∀ m, ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (closure D.carrier ×ˢ Set.Icc T c) ∧
      PParabolic.IsWeakSolution p (D.carrier ×ˢ Set.Ioo T c) u ∧
      (∀ x ∈ D.carrier, u (x,T) = gfun m x) ∧
      (∀ x ∈ frontier D.carrier, ∀ t ∈ Set.Icc T c, u (x,t) = 0) ∧
      ∀ z ∈ D.carrier ×ˢ Set.Ioo T c, (u z : EReal) ≤ w z)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ z hz, v z =
      PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ ⟨z, hz⟩)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        _root_.PParabolic.FunctionSpaces.heightReplacedSlice D v T a
          (PParabolic.HilbertVec.toVec ''
            Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ))
    (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ∀ t (ht : T < t),
      (fun x => q (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨t - T, sub_nonneg.mpr ht.le⟩ g)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime T c)
    (ht : T < t.val) (htc : t.val < c) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      ((q (x,t.val) : ℝ) : EReal) ≤ w (x,t.val) := by
  classical
  let μ : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let τ : Set.Ici (0 : ℝ) := ⟨t.val - T, by
    change 0 ≤ t.val - T
    exact sub_nonneg.mpr t.property.1⟩
  have hlimit : Tendsto
      (fun m => _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
        ((hgm m).toLp (gfun m))) atTop
      (𝓝 (_root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ gCut)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hgmLimit ε hε] with m hm
    have hcontract := _root_.PParabolic.Equation.Evolution.norm_homogeneousSemigroup_sub_le
      hn p hp D T τ ((hgm m).toLp (gfun m)) gCut
    calc
      dist (_root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
          ((hgm m).toLp (gfun m)))
          (_root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ gCut) =
        ‖_root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
            ((hgm m).toLp (gfun m)) -
          _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ gCut‖ :=
        dist_eq_norm _ _
      _ ≤ ‖(hgm m).toLp (gfun m) - gCut‖ := hcontract
      _ = dist ((hgm m).toLp (gfun m)) gCut := (dist_eq_norm _ _).symm
      _ < ε := Metric.mem_ball.mp hm
  have hclass : gCut = g := by
    apply Lp.ext
    filter_upwards [hgCut, hg,
      MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet] with x hcut hbase hx
    have hvEq : vCut (x,T) = v (x,T) := by
      apply EReal.coe_injective
      rw [hvCut (x,T) ⟨hx, hbT⟩, hv (x,T) ⟨hx, hbT⟩]
    have hcut' := hcut
    have hbase' := hbase
    change (gCut : PParabolic.Space n → ℝ) x = _ at hcut'
    change (g : PParabolic.Space n → ℝ) x = _ at hbase'
    simp [_root_.PParabolic.FunctionSpaces.heightReplacedSlice, hx] at hcut' hbase'
    rw [hvEq] at hcut'
    exact hcut'.trans hbase'.symm
  have hlimit' : Tendsto
      (fun m => _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
        ((hgm m).toLp (gfun m))) atTop
      (𝓝 (_root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ g)) := by
    simpa [hclass] using hlimit
  have horder (m : ℕ) : ∀ᵐ x ∂μ,
      ((_root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
        ((hgm m).toLp (gfun m)) x : ℝ) : EReal) ≤ w (x,t.val) := by
    obtain ⟨u, _hucont, _hweak, _huinit, _huside, hule⟩ := hsolutions m
    have hsection := lower_cutoff_dirichlet_semigroup_sections
      hn p hp D hbT hc ha ψ x₀ ρ hF vCut hvCut hvCutCont hvCutBounds χ hχdata
      gfun hgformula m (hgm m) u _hucont _hweak _huinit _huside t
    filter_upwards [hsection, MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet]
      with x hux hx
    have hcmp := hule (x,t.val) ⟨hx, ht, htc⟩
    rw [← hux]
    exact hcmp
  have hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, PParabolic.FunctionSpaces.spatialMeasure]
    exact isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI : IsFiniteMeasure μ := hμfinite
  let seq : ℕ → PParabolic.FunctionSpaces.ValueLp D.carrier := fun m =>
    _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ
      ((hgm m).toLp (gfun m))
  have hlimitOrder := _root_.PParabolic.FunctionSpaces.ae_le_of_tendsto_L2_of_ae_le μ seq
    (_root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ g)
    hlimit' (fun x => w (x,t.val)) horder
  have hqSection := hq t.val ht
  filter_upwards [hlimitOrder, hqSection] with x horderX hqX
  calc
    ((q (x,t.val) : ℝ) : EReal) =
        ((_root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ g x : ℝ) : EReal) := by
      exact congrArg (fun y : ℝ => (y : EReal)) hqX
    _ ≤ w (x,t.val) := horderX


private theorem lower_obstacle_potential_le_majorant {n : ℕ}
    (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T a : ℝ}
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (x₀ : PParabolic.Space n) (ρ : ℝ)
    (w : PParabolic.Space n × ℝ → EReal)
    (hw : w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      (PParabolic.GeneralReference.continuation D b)
      (fun z => max (ψ.function z)
        (a * ((PParabolic.HilbertVec.toVec ''
          Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ) ×ˢ
          ({T} : Set ℝ)).indicator (fun _ => (1 : ℝ)) z)))
    (z : PParabolic.Space n × ℝ)
    (hz : z ∈ PParabolic.GeneralReference.continuation D b) :
    (PParabolic.GeneralReference.balayage p D b ψ ⟨z,hz⟩) ≤ w z := by
  classical
  let U := PParabolic.GeneralReference.continuation D b
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Set.Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hwOld : w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U
      ψ.function := by
    refine ⟨hw.1, ?_⟩
    intro y hy
    have hwy := hw.2 y hy
    refine ⟨hwy.1, ?_⟩
    exact (EReal.coe_le_coe_iff.mpr (le_max_left _ _)).trans hwy.2
  have hraw :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ.function z ≤ w z := by
    change (⨅ y : PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ.function,
      y.val z) ≤ w z
    exact iInf_le_of_le ⟨w, hwOld⟩ le_rfl
  have hreg := (PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope
    U hU (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ.function)).2.1
    z hz
  simpa [PParabolic.GeneralReference.balayage, U] using hreg.trans hraw


private theorem lower_comparison_majorant_bound {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T a : ℝ}
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : PParabolic.Space n) (ρ : ℝ)
    (hF : PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ ⊆ D.carrier)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hvMatch : ∀ z hz, v z =
      PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ ⟨z,hz⟩)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        _root_.PParabolic.FunctionSpaces.heightReplacedSlice D v T a
          (PParabolic.HilbertVec.toVec ''
            Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ))
    (q : PParabolic.Space n × ℝ → ℝ)
    (hqBounds : ∀ z ∈ D.carrier ×ˢ Set.Ioi T, 0 ≤ q z ∧ q z ≤ a)
    (hqSections : ∀ t (ht : T < t),
      (fun x => q (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨t - T, sub_nonneg.mpr ht.le⟩ g)
    (Ureal : PParabolic.Space n × ℝ → ℝ)
    (hUpaste : Ureal = fun z => if T < z.2 then q z else v z)
    (hUsuper : PParabolic.IsSuperparabolic p (D.carrier ×ˢ Set.Ioi b)
      (fun z => (Ureal z : EReal)))
    (hUrange : ∀ z ∈ D.carrier ×ˢ Set.Ioi b,
      0 ≤ v z ∧ v z ≤ Ureal z ∧ Ureal z ≤ a)
    (w : PParabolic.Space n × ℝ → EReal)
    (hw : w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      (PParabolic.GeneralReference.continuation D b)
      (fun z => max (ψ.function z)
        (a * ((PParabolic.HilbertVec.toVec ''
          Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ) ×ˢ
          ({T} : Set ℝ)).indicator (fun _ => (1 : ℝ)) z))) :
    ∀ z ∈ D.carrier ×ˢ Set.Ioi b, (Ureal z : EReal) ≤ w z := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := D.carrier ×ˢ Set.Ioi b
  let μ : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν : Measure ℝ := volume.restrict (Set.Ioi b)
  let capE : PParabolic.Space n × ℝ → EReal := fun z => min (w z) (a : EReal)
  let capR : PParabolic.Space n × ℝ → ℝ := fun z => (capE z).toReal
  have hUopen : IsOpen U := by
    dsimp [U]
    exact D.geometry.1.prod isOpen_Ioi
  have hpotential (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (v z : EReal) ≤ w z := by
    have hbal := lower_obstacle_potential_le_majorant p D ψ x₀ ρ w hw z hz
    have hvbal (y : PParabolic.GeneralReference.continuation D b) :
        (v y.val : EReal) =
          PParabolic.GeneralReference.balayage p D b ψ y := by
      have hsel : (fun y : PParabolic.GeneralReference.continuation D b => v y.val) =
          PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ := by
        funext y
        exact hvMatch y.val y.property
      exact (PParabolic.GeneralReference.obstaclePotential_characterization
        hn p hp D b ψ (fun y => v y.val)).mpr hsel y
    calc
      (v z : EReal) = PParabolic.GeneralReference.balayage p D b ψ ⟨z,hz⟩ :=
        hvbal ⟨z,hz⟩
      _ ≤ w z := hbal
  have hcapTop (z : PParabolic.Space n × ℝ) : capE z ≠ ⊤ := by
    exact ne_top_of_le_ne_top (EReal.coe_ne_top a) (min_le_right _ _)
  have hcapBot (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : capE z ≠ ⊥ := by
    have hnonneg : (0 : EReal) ≤ capE z := by
      exact le_min (hw.2 z hz).1 (EReal.coe_le_coe_iff.mpr ha)
    exact ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le hnonneg)
  have hcapCast (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      (capR z : EReal) = capE z := EReal.coe_toReal (hcapTop z) (hcapBot z hz)
  have hcapRange (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      0 ≤ capR z ∧ capR z ≤ a := by
    constructor
    · apply EReal.coe_le_coe_iff.mp
      calc
        (0 : EReal) ≤ capE z :=
          le_min (hw.2 z hz).1 (EReal.coe_le_coe_iff.mpr ha)
        _ = (capR z : EReal) := (hcapCast z hz).symm
    · apply EReal.coe_le_coe_iff.mp
      calc
        (capR z : EReal) = capE z := hcapCast z hz
        _ ≤ (a : EReal) := min_le_right _ _
      
  have hcapSuperE : PParabolic.IsSuperparabolic p U capE := by
    have hconst : PParabolic.IsSuperparabolic p U (fun _ => (a : EReal)) :=
      PParabolic.IsSuperparabolic.const p U hUopen a
    have hwsuper : PParabolic.IsSuperparabolic p U w := by
      simpa [U, PParabolic.GeneralReference.continuation] using hw.1
    exact hwsuper.min hconst
  have hcapSuper : PParabolic.IsSuperparabolic p U (fun z => (capR z : EReal)) :=
    _root_.PParabolic.IsSuperparabolic.congr_on hcapSuperE
      (fun z hz => (hcapCast z hz).symm)

  have hprod : μ.prod ν = (volume : Measure (PParabolic.Space n × ℝ)).restrict U := by
    change (volume.restrict D.carrier).prod (volume.restrict (Set.Ioi b)) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hurealExt : LowerSemicontinuous
      (fun z => if z ∈ U then (Ureal z : EReal) else ⊥) :=
    _root_.PParabolic.Analysis.lowerSemicontinuous_piecewise_bot_of_isOpen hUopen (fun z => (Ureal z : EReal)) hUsuper.1
  have hurealMeas : Measurable (fun z =>
      EReal.toReal (if z ∈ U then (Ureal z : EReal) else ⊥)) :=
    measurable_ereal_toReal.comp hurealExt.measurable
  have hurealSM : AEStronglyMeasurable Ureal (μ.prod ν) := by
    have hSM : AEStronglyMeasurable
        (fun z => EReal.toReal (if z ∈ U then (Ureal z : EReal) else ⊥))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict U) :=
      hurealMeas.aestronglyMeasurable
    have hSM' : AEStronglyMeasurable Ureal
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict U) := by
      apply hSM.congr
      filter_upwards [MeasureTheory.ae_restrict_mem hUopen.measurableSet] with z hz
      simp [hz]
    rw [← hprod] at hSM'
    exact hSM'
  have hcapExt : LowerSemicontinuous
      (fun z => if z ∈ U then capE z else (⊥ : EReal)) :=
    _root_.PParabolic.Analysis.lowerSemicontinuous_piecewise_bot_of_isOpen hUopen capE hcapSuperE.1
  have hcapMeas : Measurable (fun z =>
      EReal.toReal (if z ∈ U then capE z else (⊥ : EReal))) :=
    measurable_ereal_toReal.comp hcapExt.measurable
  have hcapSM : AEStronglyMeasurable capR (μ.prod ν) := by
    have hSM : AEStronglyMeasurable
        (fun z => EReal.toReal (if z ∈ U then capE z else (⊥ : EReal)))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict U) :=
      hcapMeas.aestronglyMeasurable
    have hSM' : AEStronglyMeasurable capR
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict U) := by
      apply hSM.congr
      filter_upwards [MeasureTheory.ae_restrict_mem hUopen.measurableSet] with z hz
      simp [hz, capR, capE]
    rw [← hprod] at hSM'
    exact hSM'

  have hsection (t : ℝ) (htb : b < t) :
      ∀ᵐ x ∂μ, Ureal (x,t) ≤ capR (x,t) := by
    by_cases htT : t ≤ T
    · filter_upwards [MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet]
        with x hx
      have hz : (x,t) ∈ U := ⟨hx, htb⟩
      have hu : Ureal (x,t) = v (x,t) := by
        rw [hUpaste]
        simp [not_lt.mpr htT]
      have hpast := hpotential (x,t) hz
      have hval := hUrange (x,t) hz
      have hvlt : v (x,t) ≤ a := by rw [← hu]; exact hval.2.2
      have hmin : ((v (x,t) : ℝ) : EReal) ≤ capE (x,t) :=
        le_min hpast (EReal.coe_le_coe_iff.mpr hvlt)
      have hminR : v (x,t) ≤ capR (x,t) :=
        EReal.coe_le_coe_iff.mp
          (hmin.trans (le_of_eq (hcapCast (x,t) hz).symm))
      rw [hu]
      exact hminR
    · have htT' : T < t := lt_of_not_ge htT
      let c : ℝ := t + 1
      have htc : t < c := by dsimp [c]; linarith
      have hc : T < c := htT'.trans htc
      obtain ⟨vCut, χ, gfun, gCut, hgm, hmatchCut, hvCutCont,
          hvCutBounds, hχdata, hgformula, _hcutoffMajorant, hgCut,
          hgmLimit, hsolutions⟩ :=
        _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.lower_comparison_cutoff_dirichlet
          hn p hp D hbT hc ha ψ hψcont hψa hψT x₀ ρ hF w hw
      have hfuture := lower_comparison_future_section hn p hp D hbT hc ha
        ψ x₀ ρ hF w vCut hmatchCut hvCutCont hvCutBounds χ hχdata gfun hgformula
        gCut hgm hgCut hgmLimit hsolutions v hvMatch g hg q hqSections
        ⟨t, ⟨le_of_lt htT', le_of_lt htc⟩⟩ htT' htc
      filter_upwards [hfuture, MeasureTheory.ae_restrict_mem D.geometry.1.measurableSet]
        with x hqx hx
      have hz : (x,t) ∈ U := ⟨hx, htb⟩
      have hqle : q (x,t) ≤ a := (hqBounds (x,t) ⟨hx, htT'⟩).2
      have hqmin : ((q (x,t) : ℝ) : EReal) ≤ capE (x,t) :=
        le_min hqx (EReal.coe_le_coe_iff.mpr hqle)
      have hqminR : q (x,t) ≤ capR (x,t) :=
        EReal.coe_le_coe_iff.mp
          (hqmin.trans (le_of_eq (hcapCast (x,t) hz).symm))
      have hu : Ureal (x,t) = q (x,t) := by
        rw [hUpaste]
        simp [htT']
      rw [hu]
      exact hqminR

  have hsections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, Ureal (x,t) ≤ capR (x,t) := by
    apply (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards with t
    intro htb
    exact hsection t htb
  have hproductOrder : Ureal ≤ᵐ[μ.prod ν] capR :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections
      hurealSM hcapSM hsections
  have horder : Ureal ≤ᵐ[volume.restrict U] capR := by
    rw [← hprod]
    exact hproductOrder
  have hUlocalBound (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      |Ureal z| ≤ a := by
    have h := hUrange z hz
    rw [abs_of_nonneg (h.1.trans h.2.1)]
    exact h.2.2
  have hcapLocalBound (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      |capR z| ≤ a := by
    rw [abs_of_nonneg (hcapRange z hz).1]
    exact (hcapRange z hz).2
  have hpoint := _root_.PParabolic.IsSuperparabolic.le_of_ae_le_of_bounded hn p hp U hUopen
    Ureal capR hUsuper hcapSuper ⟨a, hUlocalBound⟩ ⟨a, hcapLocalBound⟩ horder
  intro z hz
  have hcapAt := hcapCast z hz
  calc
    (Ureal z : EReal) ≤ (capR z : EReal) := hpoint z hz
    _ = capE z := hcapAt
    _ ≤ w z := min_le_left _ _

/-- (arXiv:2610.26466v1, `lem:capacity-time-slice`):
one fixed raised orbit and its assembly-selected canonical paste lie below
every genuine mixed-obstacle majorant, hence below the literal lower
regularization of their pointwise infimum. -/

theorem lower_comparison {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T a : ℝ)
    (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a)
    (hψT : ∀ z ∈ tsupport ψ.function, z.2 < T)
    (x₀ : PParabolic.Space n) (ρ : ℝ)
    (hF : PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ ⊆ D.carrier) :
    let F : Set (PParabolic.Space n) := PParabolic.HilbertVec.toVec ''
      Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ
    let μ : Measure (PParabolic.Space n) :=
      PParabolic.FunctionSpaces.spatialMeasure D.carrier
    let mixedObstacle : PParabolic.Space n × ℝ → ℝ := fun z =>
      max (ψ.function z)
        (a * ((F ×ˢ ({T} : Set ℝ)).indicator (fun _ => (1 : ℝ)) z))
    ∃ (v : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
      (Vg q Ureal : PParabolic.Space n × ℝ → ℝ),
      (∀ z : PParabolic.GeneralReference.continuation D b,
        v z.val = PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ z) ∧
      ContinuousOn v (PParabolic.GeneralReference.continuation D b) ∧
      (∀ z ∈ PParabolic.GeneralReference.continuation D b,
        0 ≤ v z ∧ v z ≤ a) ∧
      (g : PParabolic.Space n → ℝ) =ᵐ[μ]
        _root_.PParabolic.FunctionSpaces.heightReplacedSlice D v T a F ∧
      AEStronglyMeasurable Vg
        (volume.restrict (D.carrier ×ˢ Set.Ioi T)) ∧
      PParabolic.IsPParabolic p (D.carrier ×ˢ Set.Ioi T) q ∧
      q =ᵐ[volume.restrict (D.carrier ×ˢ Set.Ioi T)] Vg ∧
      (∀ z ∈ D.carrier ×ˢ Set.Ioi T, 0 ≤ q z ∧ q z ≤ a) ∧
      (∀ t (ht : T < t),
        (fun x => q (x,t)) =ᵐ[μ]
          _root_.PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
            ⟨t - T, sub_nonneg.mpr ht.le⟩ g) ∧
      (Ureal = fun z => if T < z.2 then q z else v z) ∧
      PParabolic.IsSuperparabolic p (D.carrier ×ˢ Set.Ioi b)
        (fun z => (Ureal z : EReal)) ∧
      Ureal =ᵐ[volume.restrict (D.carrier ×ˢ Set.Ioi b)]
        (fun z => if T < z.2 then Vg z else v z) ∧
      (∀ z ∈ D.carrier ×ˢ Set.Ioi b,
        0 ≤ v z ∧ v z ≤ Ureal z ∧ Ureal z ≤ a) ∧
      (∀ c (_hc : T < c) (z : PParabolic.spaceTimeCylinder D.carrier b c),
        (Ureal z.val : EReal) = PParabolic.essLiminf
          (D.carrier ×ˢ Set.Ioo b c)
          (fun y => if T < y.2 then Vg y else v y) z) ∧
      (∀ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
          (PParabolic.GeneralReference.continuation D b) mixedObstacle,
        ∀ z ∈ D.carrier ×ˢ Set.Ioi b, (Ureal z : EReal) ≤ w z) ∧
      ∀ z ∈ D.carrier ×ˢ Set.Ioi b,
        (Ureal z : EReal) ≤
          PParabolic.Analysis.Comparison.lowerRegularization
            (D.carrier ×ˢ Set.Ioi b)
            (fun y => ⨅ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
              (PParabolic.GeneralReference.continuation D b) mixedObstacle, w y)
            z := by
  classical
  let F : Set (PParabolic.Space n) := PParabolic.HilbertVec.toVec ''
    Metric.closedBall (PParabolic.HilbertVec.ofVec x₀) ρ
  let μ : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let mixedObstacle : PParabolic.Space n × ℝ → ℝ := fun z =>
    max (ψ.function z)
      (a * ((F ×ˢ ({T} : Set ℝ)).indicator (fun _ => (1 : ℝ)) z))
  obtain ⟨v, h⟩ := _root_.PParabolic.Internal.TierC.CapacityAddedTimeSlice.canonical_glue
    hn p hp D b T a hbT ha ψ hψcont hψa hψT x₀ ρ hF
  obtain ⟨f, h⟩ := h
  obtain ⟨g, h⟩ := h
  rcases h with ⟨hvMatch, h⟩
  rcases h with ⟨hvcont, h⟩
  rcases h with ⟨_hzero, h⟩
  rcases h with ⟨_hweakOld, h⟩
  rcases h with ⟨hvbounds, h⟩
  rcases h with ⟨_hsuperOld, h⟩
  rcases h with ⟨_hoff, h⟩
  rcases h with ⟨_hf, h⟩
  rcases h with ⟨hg, h⟩
  rcases h with ⟨_hfgBounds, h⟩
  rcases h with ⟨_hboundary, h⟩
  rcases h with ⟨_hid, h⟩
  rcases h with ⟨_hcontinuousOrbit, h⟩
  rcases h with ⟨_hcontraction, h⟩
  rcases h with ⟨_hcoherence, h⟩
  obtain ⟨Sg, Vg, Kg, Qg, h⟩ := h
  rcases h with ⟨_hSg0, h⟩
  rcases h with ⟨_hSgCont, h⟩
  rcases h with ⟨_hSgPath, h⟩
  rcases h with ⟨hVgMeas, h⟩
  rcases h with ⟨_hVgLocal, h⟩
  rcases h with ⟨_hVgCoherent, h⟩
  rcases h with ⟨_hQgMem, h⟩
  rcases h with ⟨_hQgValue, h⟩
  rcases h with ⟨_hQgGradient, h⟩
  rcases h with ⟨_hfinitePath, h⟩
  rcases h with ⟨_hVgBounds, h⟩
  rcases h with ⟨_hKgMem, h⟩
  rcases h with ⟨_henergy, h⟩
  rcases h with ⟨_hzeroTrace, h⟩
  obtain ⟨q, h⟩ := h
  rcases h with ⟨hqParabolic, h⟩
  rcases h with ⟨hqAE, h⟩
  rcases h with ⟨hqBounds, h⟩
  rcases h with ⟨hqSections, h⟩
  obtain ⟨G0, h⟩ := h
  rcases h with ⟨_hG0Coherent, h⟩
  rcases h with ⟨_hG0Energy, h⟩
  obtain ⟨Ureal, h⟩ := h
  rcases h with ⟨hUpaste, h⟩
  rcases h with ⟨hUsuper, h⟩
  rcases h with ⟨hUae, h⟩
  rcases h with ⟨_hUzeroTrace, h⟩
  rcases h with ⟨hUrange, h⟩
  rcases h with ⟨hUcanonical, _hUenergy⟩
  have hmajorant (w : PParabolic.Space n × ℝ → EReal)
      (hw : w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
        (PParabolic.GeneralReference.continuation D b) mixedObstacle) :
      ∀ z ∈ D.carrier ×ˢ Set.Ioi b, (Ureal z : EReal) ≤ w z := by
    exact lower_comparison_majorant_bound hn p hp D hbT ha ψ hψcont hψa
      hψT x₀ ρ hF v (fun z hz => hvMatch ⟨z,hz⟩) g hg q hqBounds hqSections
      Ureal hUpaste hUsuper hUrange w hw
  have htargetU : LowerSemicontinuousOn
      (fun z => (Ureal z : EReal)) (D.carrier ×ˢ Set.Ioi b) := hUsuper.1
  have hUopen : IsOpen (D.carrier ×ˢ Set.Ioi b) := D.geometry.1.prod isOpen_Ioi
  have hregularized := _root_.PParabolic.Analysis.Comparison.le_lowerRegularization_iInf_of_le
    (D.carrier ×ˢ Set.Ioi b) hUopen
    (PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      (PParabolic.GeneralReference.continuation D b) mixedObstacle)
    (fun z => (Ureal z : EReal)) htargetU hmajorant
  refine ⟨v, g, Vg, q, Ureal, hvMatch, hvcont, hvbounds, ?_, hVgMeas,
    hqParabolic, hqAE, hqBounds, hqSections, hUpaste, hUsuper, hUae,
    hUrange, hUcanonical, hmajorant, hregularized⟩
  change (g : PParabolic.Space n → ℝ) =ᵐ[μ]
    (fun x => if _hx : x ∈ D.carrier then
      let vT := v (x,T)
      vT + (a - vT) * F.indicator (fun _ => (1 : ℝ)) x else 0)
  exact hg



end PParabolic.Internal.TierC.CapacityAddedTimeSlice
