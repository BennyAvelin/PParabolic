/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
import PParabolic.Analysis.MeasureTheory.ContinuousAEOrder
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.ContractionCoherence
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
import PParabolic.Existence.Reaction.HomogeneousBoundsProvider
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolicLsc
import PParabolic.Analysis.EssentialLowerLimit
import PParabolic.Equation.Weak.SignAndConstants
import PParabolic.Supersolutions.Comparison.TranslationRestriction

/-! Smooth future representative estimates for pure-zero time slices. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open PParabolic.GeneralReference PParabolic.FunctionSpaces
open PParabolic.FunctionSpaces.Evolution PParabolic.Internal.TierC
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Internal.TierC.CapacityTimeSlice

private theorem smooth_lifted_alignment {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : ReferenceDomain n) (s c : ℝ) (hsc : s < c)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D.carrier)
    (g : ValueLp D.carrier)
    (hg : (g : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] f) :
    ∃ V : Space n × ℝ → ℝ,
      ContinuousOn V (closure D.carrier ×ˢ Icc s c) ∧
      IsWeakSolution p (D.carrier ×ˢ Ioo s (c + 1)) V ∧
      (∀ z ∈ (closure D.carrier ×ˢ {s}) ∪
          (frontier D.carrier ×ˢ Icc s c), V z = f z.1) ∧
      (∀ t : ClosedTime s (c + 1),
        (fun x => V (x, t.val)) =ᵐ[spatialMeasure D.carrier]
          (PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g (c + 1) (by linarith) t :
            Space n → ℝ)) := by
  classical
  let ho := D.geometry.1
  let hb := D.geometry.2.2.1
  let hl := D.geometry.2.2.2
  have hpr := (PParabolic.isWienerExponent_iff n p).mp hp
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlo₂ : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 :=
    (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hlo : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val :=
    hpr.elim And.left (hlo₂.trans ·)
  have hp2 : p.val ≠ 2 := hpr.elim (fun h => ne_of_lt h.2) ne_of_gt
  let F : PParabolic.Existence.Replacement.SmoothLifting D.carrier s (c + 1) :=
    ⟨fun z => f z.1, univ, isOpen_univ, subset_univ _,
      (hf.comp contDiff_fst).contDiffOn⟩
  obtain ⟨hext, he, Vcor, V, hVcor, hVc, hVw, hVsec, hVbd⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_lifted_representative
      hn p hlo hp2 D.carrier ho D.geometry.2.1 hb hl s c 1 hsc zero_lt_one F
  obtain ⟨W, hW, huniq, L, U, l, q, w, du, hL, hU, hinit, hlMem,
    hsMem, hwMem, hdMem, hrep, hder, hflux⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_unique_smooth_lifted_solution
      n hn p hpr D.carrier ho hb hl he s (c + 1) hext F 0
  have hcor : Vcor = W := huniq _ hVcor
  have hf2 : MemLp f 2 (spatialMeasure D.carrier) :=
    (hf.continuous.memLp_of_hasCompactSupport hc).restrict _
  let fV : DirichletSpace hn p ho hb :=
    DirichletSpace.ofSupportedSmooth f hf hc hs
  have hfVh :
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he fV = g := by
    change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap he)
      fV = g
    rw [DirichletSpace.toValueContinuousLinearMap_ofSupportedSmooth he f hf hc hs hf2]
    exact Lp.ext (hf2.coeFn_toLp.trans hg.symm)
  have hLclass (t : ClosedTime s (c + 1)) : L t = g :=
    Lp.ext ((hL t).trans hg.symm)
  let Z := fun t : Time s (c + 1) => fV + w t
  have hprof : ∀ᵐ t ∂timeMeasure s (c + 1),
      q t = DirichletSpace.toSobolevContinuousLinearMap (Z t) := by
    filter_upwards [hrep] with t h
    have hlEq : l t = DirichletSpace.toSobolevContinuousLinearMap fV := by
      apply PParabolic.Sobolev.value_injective p ho
      change (l t).val.fst =
        (DirichletSpace.toSobolevContinuousLinearMap fV).val.fst
      rw [DirichletSpace.toSobolevContinuousLinearMap_fst]
      apply Lp.ext
      exact h.2.1.trans (hg.symm.trans
        ((by rw [← hfVh]; exact DirichletSpace.toValueLp_ae he fV) :
          (g : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] fV.scalarLp))
    rw [h.2.2.2.1, hlEq, show Z t = fV + w t from rfl, map_add]
    rfl
  let : IsFiniteMeasure (timeMeasure s (c + 1)) := by infer_instance
  have hZmem : MemLp Z p.q (timeMeasure s (c + 1)) :=
    (memLp_const fV).add hwMem
  have hZvalue : ∀ᵐ t ∂timeMeasure s (c + 1),
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he
        (Z t) = U.interior t := by
    filter_upwards [hrep] with t ht
    change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he
        (fV + w t) = U (Time.toClosed t)
    rw [DirichletSpace.toValueLp_add, hfVh, ht.1, hU,
      ContinuousMap.add_apply, hLclass]
    exact add_comm _ _
  have hZflux : ∀ᵐ t ∂timeMeasure s (c + 1),
      ∀ v : DirichletSpace hn p ho hb,
        du t v + (∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((Z t).gradientLp x))
          (v.gradientLp x) ∂spatialMeasure D.carrier) = 0 := by
    filter_upwards [hflux, hprof] with t ht hs
    intro v
    simpa only [hs, DirichletSpace.toSobolevContinuousLinearMap_snd] using
      (ht v).2
  have hsol :
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb he
        hext g (fun _ _ _ => 0) U := by
    refine ⟨by rw [hinit, hLclass, zero_add], Z, du, hZmem, hdMem,
      hZvalue, hder, ?_⟩
    filter_upwards [hZflux] with t ht
    intro v
    simpa using ht v
  have hzero :
      PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D.carrier s
        (c + 1) 0 (fun _ _ _ => (0 : ℝ)) := by
    refine ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩, ?_⟩
    exact Eventually.of_forall fun _ => ⟨fun _ => by simp, antitone_const⟩
  obtain ⟨P, hP, _, hPuniq⟩ :=
    PParabolic.existsUnique_reaction_solution n hn p he D.carrier ho hb hl
      s (c + 1) hext 0 (fun _ _ _ => 0) hzero g
  have hP' := (PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D s g (c + 1) hext).1
  have hEq : U = PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g (c + 1) hext :=
    (hPuniq _ hsol).trans (hPuniq _ hP').symm
  refine ⟨V, hVc, hVw, hVbd, fun t => ?_⟩
  rw [← hEq]
  refine (hVsec t).trans ?_
  rw [hcor, hU, ContinuousMap.add_apply]
  filter_upwards [hL t, Lp.coeFn_add (W t) (L t)] with x hlx hx
  simpa [F, hlx] using hx.symm

private theorem finite_path_eq_semigroup_at {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : ReferenceDomain n) (s c : ℝ) (hsc : s < c)
    (g : ValueLp D.carrier) (t : ClosedTime s c) :
    PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g (c + 1) (by linarith)
        ⟨t.val, t.property.1, le_trans t.property.2 (by linarith)⟩ =
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s
        ⟨t.val - s, sub_nonneg.mpr t.property.1⟩ g := by
  classical
  let R := s + (t.val - s) + 1
  let τ : Set.Ici (0 : ℝ) := ⟨t.val - s, sub_nonneg.mpr t.property.1⟩
  have hsR : s < R := by dsimp [R]; linarith [t.property.1]
  have hsC : s < c + 1 := by linarith
  have htimeC : t.val ≤ c + 1 := by linarith [t.property.2]
  have htimeR : t.val ≤ R := by dsimp [R]; linarith
  let C := min (c + 1) R
  have hsCmin : s < C := lt_min hsC hsR
  have hCt : t.val ≤ C := le_min htimeC htimeR
  let tC : ClosedTime s C := ⟨t.val, t.property.1, hCt⟩
  let tLarge : ClosedTime s (c + 1) :=
    ⟨t.val, t.property.1, htimeC⟩
  let tR : ClosedTime s R := ⟨t.val, t.property.1, htimeR⟩
  have hCCompat := PParabolic.Equation.Evolution.homogeneousPath_compatible hn p hp D s C (c + 1)
    hsCmin (min_le_left _ _) g tC
  have hRCompat := PParabolic.Equation.Evolution.homogeneousPath_compatible hn p hp D s C R
    hsCmin (min_le_right _ _) g tC
  have hCeq :
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g (c + 1) (by linarith)
          ⟨t.val, t.property.1, le_trans t.property.2 (by linarith)⟩ =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g C hsCmin tC := by
    simpa [tC, tLarge] using hCCompat.symm
  have hReq :
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g C hsCmin tC =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g R hsR tR := by
    simpa [tC, tR] using hRCompat
  have hEval :
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s τ g =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g R hsR tR := by
    unfold PParabolic.Equation.Evolution.homogeneousSemigroup
    apply congrArg (PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g R hsR)
    apply Subtype.ext
    dsimp [R, τ]
    ring
  calc
    PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g (c + 1) (by linarith)
        ⟨t.val, t.property.1, le_trans t.property.2 (by linarith)⟩ =
        PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g C hsCmin tC := hCeq
    _ = PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g R hsR tR := hReq
    _ = PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s τ g := hEval.symm

private theorem continuous_weak_subparabolic {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (U K : Set (Space n × ℝ)) (hU : IsOpen U) (hUK : U ⊆ K)
    (v : Space n × ℝ → ℝ)
    (hv : ContinuousOn v K)
    (hw : PParabolic.IsWeakSolution p U v) :
    PParabolic.IsSubparabolic p U (fun z => (v z : EReal)) := by
  classical
  let w : Space n × ℝ → ℝ := fun z => -v z
  have hwcont : ContinuousOn w U := hv.neg.mono hUK
  have hwsub : PParabolic.IsWeakSubsolution p U v := by
    obtain ⟨hloc, G, hG, heq⟩ := hw
    exact ⟨hloc, G, hG, fun φ _ => (heq φ).le⟩
  have hwsuper : PParabolic.IsWeakSupersolution p U w := by
    exact (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub
      p U w).2 (by simpa [w] using hwsub)
  have hlower : ∀ z ∈ U, ∃ V : Set (Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ w y := by
    intro z hz
    have hAt : ContinuousAt w z :=
      (hwcont z hz).continuousAt (hU.mem_nhds hz)
    have hnear : {y | w y ∈ Metric.ball (w z) (1 : ℝ)} ∈ 𝓝 z :=
      hAt (Metric.ball_mem_nhds (w z) zero_lt_one)
    obtain ⟨V, hVsub, hVopen, hzV⟩ := mem_nhds_iff.mp hnear
    refine ⟨V, hVopen.mem_nhds hzV, w z - 1, ?_⟩
    filter_upwards [ae_restrict_mem hVopen.measurableSet] with y hy
    have hball := hVsub hy
    have hdist : dist (w y) (w z) < 1 := Metric.mem_ball.mp hball
    rw [Real.dist_eq] at hdist
    have hleft := (abs_lt.mp hdist).1
    linarith
  obtain ⟨vcan, hrep, hsuper⟩ :=
    PParabolic.Supersolutions.Internal.Comparison.weak_to_superparabolic_lsc_source
      hn p U hU w hwsuper hlower
  have hEq : EqOn vcan (fun z => -(v z : EReal)) U := by
    intro z hz
    have hAt : ContinuousAt w z :=
      (hwcont z hz).continuousAt (hU.mem_nhds hz)
    rw [hrep ⟨z, hz⟩,
      PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
        U hU w ⟨z, hz⟩ hAt]
    simp [w]
  change PParabolic.IsSuperparabolic p U (fun z => -(v z : EReal))
  exact PParabolic.IsSuperparabolic.congr_on hsuper hEq

/-- On each time slice of the closed interval, the smooth lifted Dirichlet representative agrees
almost everywhere in space with the selected homogeneous semigroup. -/
theorem pure_zero_smooth_future {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (D : ReferenceDomain n) (s c : ℝ) (hsc : s < c)
    (f : Space n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D.carrier)
    (M : ℝ) (hM : 0 ≤ M)
    (hf0 : ∀ x, 0 ≤ f x) (hfM : ∀ x, f x ≤ M) :
    ∃ v : Space n × ℝ → ℝ,
      ContinuousOn v (closure D.carrier ×ˢ Icc s c) ∧
      IsWeakSolution p (D.carrier ×ˢ Ioo s c) v ∧
      IsSubparabolic p (D.carrier ×ˢ Ioo s c) (fun z => (v z : EReal)) ∧
      (∀ x ∈ closure D.carrier, v (x, s) = f x) ∧
      (∀ x ∈ frontier D.carrier, ∀ t ∈ Icc s c, v (x, t) = 0) ∧
      (∀ z ∈ closure D.carrier ×ˢ Icc s c, 0 ≤ v z ∧ v z ≤ M) ∧
      (∀ t : ClosedTime s c,
        (fun x => v (x, t.val)) =ᵐ[spatialMeasure D.carrier]
          (PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D s
            ⟨t.val - s, sub_nonneg.mpr t.property.1⟩
            (((hf.continuous.memLp_of_hasCompactSupport hc).restrict _).toLp f) :
            Space n → ℝ)) := by
  classical
  have hf2 : MemLp f 2 (spatialMeasure D.carrier) :=
    (hf.continuous.memLp_of_hasCompactSupport hc).restrict _
  let g : ValueLp D.carrier := hf2.toLp f
  have hg : (g : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] f := hf2.coeFn_toLp
  obtain ⟨v, hvcont, hvweakLarge, hvbd, hvsec⟩ :=
    smooth_lifted_alignment hn p hp D s c hsc f hf hc hs g hg
  let U : Set (Space n × ℝ) := D.carrier ×ˢ Ioo s c
  let K : Set (Space n × ℝ) := closure D.carrier ×ˢ Icc s c
  have hU : IsOpen U := D.geometry.1.prod isOpen_Ioo
  have hUK : U ⊆ K := by
    rintro z ⟨hx, ht, ht'⟩
    exact ⟨subset_closure hx, ht.le, ht'.le⟩
  have hweak : IsWeakSolution p U v := by
    obtain ⟨hloc, G, hG, heq⟩ := hvweakLarge
    have hsub : U ⊆ D.carrier ×ˢ Ioo s (c + 1) := by
      rintro z ⟨hx, ht, ht'⟩
      exact ⟨hx, ht, lt_trans ht' (by linarith)⟩
    refine ⟨?_, G, ?_, ?_⟩
    · refine ⟨hloc.1.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
      intro E hE a b hab hcompact hEsub
      exact hloc.2 E hE a b hab hcompact (hEsub.trans hsub)
    · refine ⟨hG.1.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
      intro E hE a b hab hcompact hEsub
      exact hG.2 E hE a b hab hcompact (hEsub.trans hsub)
    · intro φ
      let ψ : PParabolic.Analysis.smoothTestSubmodule
          (D.carrier ×ˢ Ioo s (c + 1)) :=
        ⟨φ.val, φ.property.1, φ.property.2.1,
          φ.property.2.2.trans hsub⟩
      have htr (S : Set (Space n × ℝ))
          (hS : tsupport φ.val ⊆ S) :
          (∫ y in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
            p v G φ.val y) =
            ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
              p v G φ.val y := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
            p v G φ.val
            (fun hy' => hy (hS hy'))
      rw [htr U φ.property.2.2, ← htr _ ψ.property.2.2]
      exact heq ψ
  have hsubpara := continuous_weak_subparabolic
    hn p U K hU hUK v hvcont hweak
  have hfzeroFrontier : ∀ x ∈ frontier D.carrier, f x = 0 := by
    intro x hx
    have hxnot : x ∉ D.carrier := by
      rw [D.geometry.1.frontier_eq] at hx
      exact hx.2
    by_contra hfx
    exact hxnot (hs (subset_tsupport f hfx))
  have hinit (x : Space n) (hx : x ∈ closure D.carrier) :
      v (x, s) = f x := by
    exact hvbd (x, s) (Or.inl ⟨hx, Set.mem_singleton s⟩)
  have hlateral (x : Space n) (hx : x ∈ frontier D.carrier)
      (t : ℝ) (ht : t ∈ Icc s c) : v (x, t) = 0 := by
    rw [hvbd (x, t) (Or.inr ⟨hx, ht⟩), hfzeroFrontier x hx]
  have hpathBounds :=
    PParabolic.Existence.Internal.homogeneous_evolution_bounds
      n hn p (PParabolic.IsWienerExponent.isEnergyExponent hn p hp) D.carrier D.geometry.1
      D.geometry.2.2.1 D.geometry.2.2.2 s (c + 1) (by linarith)
      M g (by
        filter_upwards [hg] with x hx
        rw [hx]
        exact ⟨hf0 x, hfM x⟩)
      (PParabolic.Equation.Evolution.homogeneousPath hn p hp D s g (c + 1) (by linarith))
      ((PParabolic.Equation.Evolution.homogeneousPath_spec hn p hp D s g (c + 1) (by linarith)).1)
  have hpointBounds (x : Space n) (hx : x ∈ D.carrier)
      (t : ClosedTime s c) : 0 ≤ v (x, t.val) ∧ v (x, t.val) ≤ M := by
    let tExt : ClosedTime s (c + 1) :=
      ⟨t.val, t.property.1, le_trans t.property.2 (by linarith)⟩
    have hsections := hvsec tExt
    have hpathBound := hpathBounds tExt
    have hlowAE : (fun y => 0) ≤ᵐ[spatialMeasure D.carrier]
        fun y => v (y, t.val) := by
      filter_upwards [hsections, hpathBound] with y hy hbound
      rw [hy]
      exact hbound.1
    have hhighAE : (fun y => v (y, t.val)) ≤ᵐ[spatialMeasure D.carrier]
        fun _ => M := by
      filter_upwards [hsections, hpathBound] with y hy hbound
      rw [hy]
      exact hbound.2
    have hslice : ContinuousOn (fun y => v (y, t.val)) D.carrier :=
      hvcont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy => ⟨subset_closure hy, t.property.1, t.property.2⟩)
    exact ⟨PParabolic.Analysis.continuousOn_le_of_ae_le_space D.geometry.1 _ _
        continuousOn_const hslice hlowAE x hx,
      PParabolic.Analysis.continuousOn_le_of_ae_le_space D.geometry.1 _ _
        hslice continuousOn_const hhighAE x hx⟩
  have hclosedBounds (z : Space n × ℝ)
      (hz : z ∈ closure D.carrier ×ˢ Icc s c) : 0 ≤ v z ∧ v z ≤ M := by
    rcases z with ⟨x, t⟩
    rcases hz with ⟨hx, ht⟩
    by_cases hxD : x ∈ D.carrier
    · exact hpointBounds x hxD ⟨t, ht.1, ht.2⟩
    · have hxf : x ∈ frontier D.carrier := by
        rw [D.geometry.1.frontier_eq]
        exact ⟨hx, hxD⟩
      rw [hlateral x hxf t ht]
      exact ⟨by norm_num, hM⟩
  refine ⟨v, hvcont, hweak, hsubpara, hinit, hlateral, hclosedBounds, ?_⟩
  intro t
  let tExt : ClosedTime s (c + 1) :=
    ⟨t.val, t.property.1, le_trans t.property.2 (by linarith)⟩
  have hsec := hvsec tExt
  have hcompat := finite_path_eq_semigroup_at hn p hp D s c hsc g t
  simpa only [tExt, g, hcompat] using hsec

end PParabolic.Internal.TierC.CapacityTimeSlice
