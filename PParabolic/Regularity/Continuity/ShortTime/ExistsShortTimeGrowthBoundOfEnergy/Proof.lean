/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Degenerate.Necessity.ForcedFlux
public import PParabolic.Regularity.Degenerate.InteriorContinuity
public import PParabolic.Boundary.Necessity.GrowthShortTime
public import PParabolic.Boundary.Necessity.ForcedWaitingVanishing
public import PParabolic.Equation.API.WeakForcedSolution
public import PParabolic.Regularity.Continuity.ShortTime.ExistsShortTimeGrowthBoundOfEnergy.RepresentativeTransfer

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace PParabolic.Internal.TierB

/-- Proof module for `exists_short_time_growth_bound_of_energy` ((manuscript, `sec:waiting`)). -/
theorem exists_short_time_growth_bound_of_energy
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ (b T : ℝ) (hT : 0 < T)
      (U f : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ R : ℝ, 0 < R → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b (b+T) U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ b (b+T) U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T)) →
      (∃ Kf : Set (PParabolic.Space n × ℝ), IsCompact Kf ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T),
          y ∉ Kf → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T), 0 ≤ f y) →
      (∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure univ b (b+T),
        0 ≤ U y ∧ U y ≤ M) →
    ∀ (Q : C(Ico b (b+T), Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time b (b+T),
        (Q ⟨t.val,t.property.1.le,t.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          (fun x => U (x,t.val))) →
      let ν := (n:ℝ)+p.val/(p.val-2)
      let N₀ := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Q ⟨b,le_rfl,by linarith⟩ x)
      let FI := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (PParabolic.euclideanBall r.val) b (b+T))
      BddAbove N₀ → BddAbove FI →
      let B := sSup N₀+sSup FI
      T*B^(p.val-2) ≤ c₀ →
      let A := fun t : PParabolic.FunctionSpaces.Evolution.Time b (b+T) =>
        Set.range (fun r : {r : ℝ // 0 < r} => r.val^(-ν) *
          ∫ x in PParabolic.euclideanBall r.val, Q ⟨t.val,t.property.1.le,t.property.2⟩ x)
      (∀ t, BddAbove (A t)) ∧
      BddAbove (Set.range (fun t => sSup (A t))) ∧
      (∀ t r, r ∈ A t → r ≤ C₀*B) ∧
      sSup (Set.range (fun t => sSup (A t))) ≤ C₀*B := by
  classical
  obtain ⟨c, C₁, C₂, K, c₀, hc, hC₁, hC₂, hK, hc₀, H⟩ :=
    PParabolic.Boundary.Internal.Necessity.growth_zero_budget_and_first_hit_local_source
      n hn p hp2
  have hKpos : 0 < K := by linarith
  refine ⟨c₀, K, hc₀, hKpos, ?_⟩
  intro b T hT U f G hball hraw hf hfsupport hf0 hUbound Q hQ ν N₀ FI hN0 hFI B hsmall A
  have hbt : b < b + T := by linarith
  obtain ⟨V, hVcont, hVeq, ⟨M₀, hM₀, hVbounds⟩, hQV, hballV,
      hlocalV, hEbottom, hrawV⟩ :=
    _root_.PParabolic.Internal.TierB.ExistsShortTimeGrowthBoundOfEnergy.exists_bounded_continuous_representative_with_energy
      (n := n) hn p hp2 b T hT U f G hball hraw hf hfsupport hf0 hUbound Q hQ

  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder Set.univ b (b + T)
  have hVcont' : ContinuousOn V (Set.univ ×ˢ Ioo b (b + T)) := by
    simpa only [Ω, PParabolic.spaceTimeCylinder] using hVcont
  have hVbound' : ∀ y ∈ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b + T),
      |V y| ≤ M₀ := by
    intro y hy
    have hy' := hVbounds y (by simpa only [Ω, PParabolic.spaceTimeCylinder] using hy)
    have hleft : -M₀ ≤ V y := (neg_nonpos.mpr hM₀).trans hy'.1
    exact abs_le.mpr ⟨hleft, hy'.2⟩
  have hVnonneg' : ∀ y ∈ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo b (b + T),
      0 ≤ V y := by
    intro y hy
    exact (hVbounds y (by simpa only [Ω, PParabolic.spaceTimeCylinder] using hy)).1

  have hnorm := PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val hp2
  have hN0g : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
        ∫ x in PParabolic.euclideanBall r.val, Q ⟨b, le_rfl, by linarith⟩ x)) := by
    simpa only [N₀, ν, ← hnorm.1] using hN0
  have hFIg : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
        ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (PParabolic.euclideanBall r.val) b (b + T))) := by
    simpa only [FI, ν, ← hnorm.1] using hFI

  have hmid : b < b + T / 2 := by linarith
  let i : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b + T / 2) → Ico b (b + T) :=
    fun t => ⟨t.val, t.property.1, by linarith [t.property.2]⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b + T / 2),
      Lp ℝ 1 (volume : Measure (PParabolic.Space n))) :=
    ⟨fun t => Q (i t), Q.continuous.comp hi⟩
  have hs (s : PParabolic.FunctionSpaces.Evolution.Time b (b + T / 2)) :
      ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
        0 ≤ Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) x := by
    have heq :
        (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume]
          (fun x => V (x, s.val)) := by
      exact hQV ⟨s.val, s.property.1, by linarith [s.property.2]⟩
    filter_upwards [heq] with x hx
    rw [hx]
    exact hVnonneg' (x, s.val)
      ⟨mem_univ _, s.property.1, by linarith [s.property.2]⟩
  have hint : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b + T / 2),
      Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) ∈
        Ici (0 : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) := by
    filter_upwards [ae_of_all _ hs] with s hh
    exact (Lp.coeFn_nonneg (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s))).mp hh
  have hclosed := PParabolic.Regularity.Internal.closed_path_mem_of_ae_interior
    hmid Qw isClosed_Ici hint
  have hq₀ : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
      0 ≤ Q ⟨b, le_rfl, by linarith⟩ x := by
    exact (Lp.coeFn_nonneg
      (Qw (PParabolic.FunctionSpaces.Evolution.initialTime hmid))).mpr
        (hclosed (PParabolic.FunctionSpaces.Evolution.initialTime hmid))
  have hfint := PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable
    f hf hfsupport
  have hterms := PParabolic.Boundary.Internal.Necessity.growth_initial_and_source_terms
    p.val b (b + T) b 1 (by linarith) (by norm_num)
    (Q ⟨b, le_rfl, by linarith⟩) hq₀ f hfint hf0 hN0g hFIg

  let Bgrowth : ℝ :=
    (sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
        ∫ x in PParabolic.euclideanBall r.val, Q ⟨b, le_rfl, by linarith⟩ x)) +
     sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
        ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (PParabolic.euclideanBall r.val) b (b + T))))
  have hB : 0 ≤ Bgrowth := by
    dsimp only [Bgrowth]
    exact add_nonneg hterms.1 hterms.2.1
  have hBgrowth_eq : Bgrowth = B := by
    simp only [Bgrowth, B, N₀, FI, ν, hnorm.1]
  have hsmall' : T * Bgrowth ^ (p.val - 2) ≤ c₀ := by
    rw [hBgrowth_eq]
    exact hsmall

  have hres := H b T hT V f G hlocalV hEbottom hrawV hf hfsupport hf0
    hVcont' ⟨M₀, hVbound'⟩ hVnonneg' Q hQV hN0g hFIg
  dsimp only at hres

  have hpointV (t : PParabolic.FunctionSpaces.Evolution.Time b (b + T))
      (r : {r : ℝ // 0 < r}) :
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
        ∫ x in PParabolic.euclideanBall r.val, V (x, t.val) ≤ K * Bgrowth := by
    rcases eq_or_lt_of_le hB with hz | hp
    · have hzero := (hres.1 hz.symm).2.2.2.2
      have hintzero : ∫ x in PParabolic.euclideanBall r.val, V (x, t.val) = 0 := by
        have hfun : (fun x => V (x, t.val)) = fun _ => 0 := by
          funext x
          exact hzero t x
        simp [hfun]
      rw [hintzero]
      simpa only [mul_zero] using (mul_nonneg hKpos.le hB)
    · have hfirst := (hres.2 hp hsmall').2.2.1 t r.val r.property
      obtain ⟨Qv, hQid, _⟩ := hfirst
      let τ := t.val - b
      have hbtau : b < b + τ := by dsimp [τ]; linarith [t.property.1]
      let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
        Set.range (fun q : {q : ℝ // r.val ≤ q} =>
          q.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
            ∫ x in PParabolic.euclideanBall q.val, v x)
      let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b + τ) → ℝ :=
        fun s => sSup (A (Qv s))
      let M : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b + τ) → ℝ := fun s =>
        sSup (N '' {v : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b + τ) |
          v.val ≤ s.val})
      have htrace := PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties
        hbtau p.val r.val hp2 r.property Qv
      have hterm : r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
          (∫ x in PParabolic.euclideanBall r.val,
            Qv (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) x) ≤
          N (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) :=
        le_csSup (htrace.1 (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau))
          ⟨⟨r.val, le_rfl⟩, rfl⟩
      have hN := (hres.2 hp hsmall').2.2.1 t r.val r.property
      obtain ⟨Qx, hQx, _hM, hNbound, _⟩ := hN
      have hQeq : Qx = Qv := by
        ext s
        rw [hQx, hQid]
      subst Qx
      have hNle := hNbound
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau)
        (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) le_rfl
      have hQterm :
          (Qv (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) : PParabolic.Space n → ℝ) =ᵐ[volume]
            (fun x => V (x, t.val)) := by
        rw [hQid]
        simpa only [PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,
          show b + (t.val - b) = t.val by ring] using hQV t
      have hQint :
          (∫ x in PParabolic.euclideanBall r.val,
            Qv (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) x) =
            ∫ x in PParabolic.euclideanBall r.val, V (x, t.val) :=
        integral_congr_ae (ae_mono Measure.restrict_le_self hQterm)
      rw [← hQint]
      exact hterm.trans hNle

  have hpoint : ∀ (t : PParabolic.FunctionSpaces.Evolution.Time b (b + T))
      (r : {r : ℝ // 0 < r}),
      r.val ^ (-ν) *
        ∫ x in PParabolic.euclideanBall r.val,
          Q ⟨t.val, t.property.1.le, t.property.2⟩ x ≤ K * B := by
    intro t r
    have hQint :
        (∫ x in PParabolic.euclideanBall r.val,
          Q ⟨t.val, t.property.1.le, t.property.2⟩ x) =
          ∫ x in PParabolic.euclideanBall r.val, V (x, t.val) :=
      integral_congr_ae (ae_mono Measure.restrict_le_self (hQV t))
    calc
      r.val ^ (-ν) *
          ∫ x in PParabolic.euclideanBall r.val,
            Q ⟨t.val, t.property.1.le, t.property.2⟩ x =
          r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
            ∫ x in PParabolic.euclideanBall r.val, V (x, t.val) := by
              simp only [hQint, ν, ← hnorm.1]
      _ ≤ K * Bgrowth := hpointV t r
      _ = K * B := by rw [hBgrowth_eq]

  have hAt : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b (b + T),
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-ν) *
          ∫ x in PParabolic.euclideanBall r.val,
            Q ⟨t.val, t.property.1.le, t.property.2⟩ x)) := by
    intro t
    refine ⟨K * B, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact hpoint t r
  have htimepoint : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b (b + T),
      sSup (A t) ≤ K * B := by
    intro t
    exact csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨r, rfl⟩; exact hpoint t r)

  let _ : Nonempty (PParabolic.FunctionSpaces.Evolution.Time b (b + T)) :=
    ⟨⟨b + T / 2, by constructor <;> linarith⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact hAt t
  · refine ⟨K * B, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact htimepoint t
  · intro t a ha
    rcases ha with ⟨r, rfl⟩
    exact hpoint t r
  · exact csSup_le (Set.range_nonempty _)
      (by rintro _ ⟨t, rfl⟩; exact htimepoint t)

end PParabolic.Internal.TierB
