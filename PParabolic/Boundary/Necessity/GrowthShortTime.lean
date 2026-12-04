/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Necessity.GrowthZeroFirstHit

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter
open scoped ENNReal Topology
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- Short-time growth bound for the original whole-space energy solution. -/
private theorem growth_short_time_local_source
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
    ∀ (b T : ℝ) (hT : 0 < T)
      (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ b (b+T) U G →
      (∀ R : ℝ, 0 < R → ∀ s : ℝ, b < s → s < b+T →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (2*R)) b s U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b (b+T) U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T)) →
      (∃ Kf : Set (PParabolic.Space n × ℝ), IsCompact Kf ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T), y ∉ Kf → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b (b+T), 0 ≤ f y) →
      ContinuousOn U (Set.univ ×ˢ Ioo b (b+T)) →
      (∃ Ku : ℝ, ∀ y ∈ Set.univ ×ˢ Ioo b (b+T), |U y| ≤ Ku) →
      (∀ y ∈ Set.univ ×ˢ Ioo b (b+T), 0 ≤ U y) →
    ∀ (Q : C(Ico b (b+T), Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s : PParabolic.FunctionSpaces.Evolution.Time b (b+T),
        (Q ⟨s.val,s.property.1.le,s.property.2⟩ : PParabolic.Space n → ℝ) =ᵐ[volume]
          fun x => U (x,s.val)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val,
          Q ⟨b,le_rfl,by linarith⟩ x)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) *
          ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T)) ) →
    let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, Q ⟨b,le_rfl,by linarith⟩ x))
    let FI := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b (b+T)))
    let B := N₀+FI
    T*B^(p.val-2) ≤ c₀ →
    let A := fun (t : PParabolic.FunctionSpaces.Evolution.Time b (b+T)) => Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*∫ x in PParabolic.euclideanBall r.val, U (x,t.val))
    (∀ t, BddAbove (A t)) ∧
    BddAbove (Set.range (fun t => sSup (A t))) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b (b+T)) (r : {r : ℝ // 0 < r}),
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*∫ x in PParabolic.euclideanBall r.val, U (x,t.val) ≤ C₀*B) ∧
    sSup (Set.range (fun t => sSup (A t))) ≤ C₀*B := by
  obtain ⟨c,C₁,C₂,K,c₀,hc,hC₁,hC₂,hK,hc₀,H⟩ :=
    PParabolic.Boundary.Internal.Necessity.growth_zero_budget_and_first_hit_local_source n hn p hp2
  have hK0 : 0 < K := by linarith
  refine ⟨c₀,K,hc₀,hK0,?_⟩
  intro b T hT U f G hlocal hE he hf hfcompact hf0 hcont hbound hU0 Q hQ hN0 hFI
  dsimp only
  intro hsmall
  have hmid : b < b+T/2 := by linarith
  let i : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T/2) → Ico b (b+T) := fun t =>
    ⟨t.val,t.property.1,by linarith [t.property.2]⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T/2), Lp ℝ 1 (volume : Measure (PParabolic.Space n))) :=
    ⟨fun t => Q (i t), Q.continuous.comp hi⟩
  have hs (s : PParabolic.FunctionSpaces.Evolution.Time b (b+T/2)) : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)),
      0 ≤ Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) x := by
    have heq : (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val) := by
      exact hQ ⟨s.val,s.property.1,by linarith [s.property.2]⟩
    filter_upwards [heq] with x hx
    rw [hx]
    exact hU0 (x,s.val) ⟨mem_univ _,s.property.1,by linarith [s.property.2]⟩
  have hint : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+T/2),
      Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) ∈ Ici (0 : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) := by
    filter_upwards [ae_of_all _ hs] with s hh
    exact (Lp.coeFn_nonneg (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s))).mp hh
  have hclosed := PParabolic.Regularity.Internal.closed_path_mem_of_ae_interior hmid Qw isClosed_Ici hint
  have hq0 : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Q ⟨b,le_rfl,by linarith⟩ x := by
    exact (Lp.coeFn_nonneg (Qw (PParabolic.FunctionSpaces.Evolution.initialTime hmid))).mpr (hclosed (PParabolic.FunctionSpaces.Evolution.initialTime hmid))
  have hterms := PParabolic.Boundary.Internal.Necessity.growth_initial_and_source_terms p.val b (b+T) b 1 (by linarith) (by norm_num)
    (Q ⟨b,le_rfl,by linarith⟩) hq0 f (PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable f hf hfcompact) hf0 hN0 hFI
  have hB := add_nonneg hterms.1 hterms.2.1
  have hres := H b T hT U f G hlocal hE he hf hfcompact hf0 hcont hbound hU0 Q hQ hN0 hFI
  dsimp only at hres
  let B : ℝ := (sSup (Set.range (fun q : {q : ℝ // 0 < q} =>
        q.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*∫ x in PParabolic.euclideanBall q.val, Q ⟨b,le_rfl,by linarith⟩ x)) +
        sSup (Set.range (fun q : {q : ℝ // 0 < q} =>
        q.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall q.val) b (b+T))))
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.Time b (b+T)) (r : {r : ℝ // 0 < r}) :
      r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*∫ x in PParabolic.euclideanBall r.val, U (x,t.val) ≤ K*B := by
    rcases eq_or_lt_of_le hB with hz | hp
    · have hu := (hres.1 hz.symm).2.2.2.2
      dsimp [B]
      simp only [hu t, integral_zero, mul_zero, ← hz, le_refl]
    · obtain ⟨Qv,hQid,_⟩ := (hres.2 hp hsmall).2.2.1 t r.val r.property
      let τ := t.val-b
      have hbtau : b < b+τ := by dsimp [τ]; linarith [t.property.1]
      let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
        Set.range (fun q : {q : ℝ // r.val ≤ q} =>
          q.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*∫ x in PParabolic.euclideanBall q.val, v x)
      let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ) → ℝ := fun s => sSup (A (Qv s))
      have htrace := PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties hbtau p.val r.val hp2 r.property Qv
      have hterm : r.val^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*(∫ x in PParabolic.euclideanBall r.val, Qv (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) x) ≤ N (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) :=
        le_csSup (htrace.1 (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau)) ⟨⟨r.val,le_rfl⟩,rfl⟩
      have hN := (hres.2 hp hsmall).2.2.1 t r.val r.property
      obtain ⟨Qx,hQx,hM,hNbound,_⟩ := hN
      have hQeq : Qx = Qv := by
        ext s
        rw [hQx, hQid]
      subst Qx
      have hNle := hNbound (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) le_rfl
      have hQterm : (Qv (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,t.val) := by
        rw [hQid]
        simpa only [PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,show b+(t.val-b)=t.val by ring] using hQ t
      have hQint : (∫ x in PParabolic.euclideanBall r.val, Qv (PParabolic.FunctionSpaces.Evolution.terminalTime hbtau) x) =
          ∫ x in PParabolic.euclideanBall r.val, U (x,t.val) :=
        integral_congr_ae (ae_mono Measure.restrict_le_self hQterm)
      rw [← hQint]
      exact hterm.trans hNle
  refine ⟨?_,?_,hpoint,?_⟩
  · intro t
    exact ⟨K*B, by rintro _ ⟨r,rfl⟩; exact hpoint t r⟩
  · refine ⟨K*B,?_⟩
    rintro _ ⟨t,rfl⟩
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨r,rfl⟩; exact hpoint t r)
  · let _ : Nonempty (PParabolic.FunctionSpaces.Evolution.Time b (b+T)) := ⟨⟨b+T/2, by constructor <;> linarith⟩⟩
    exact csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨t,rfl⟩
      exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨r,rfl⟩; exact hpoint t r))

end Wiener.Necessity
