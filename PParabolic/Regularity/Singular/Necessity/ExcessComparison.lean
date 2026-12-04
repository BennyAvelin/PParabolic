/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Existence.Reaction.HomogeneousBoundsProvider
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PParabolic.Regularity.Upper.Energy.Terminal
public import PParabolic.Regularity.Upper.Energy.Dirichlet
public import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Regularity.Entropy.Estimate.ContinuousRepresentative
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
open MeasureTheory
namespace Wiener.Necessity

-- BEGIN DECLARATION exists_shifted_excess_comparison
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_shifted_excess_comparison
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T)
    (c H : ℝ) (hc : 0 ≤ c) (hcH : c < H)
    (u0 : PParabolic.Space n → ℝ) (hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
    (hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ u0 x ∧ u0 x ≤ H) :
    let hpH : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hd1 : (0 : ℝ) < (n : ℝ)+1 := by positivity
      have hd2 : (0 : ℝ) < (n : ℝ)+2 := by positivity
      have hcmp : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) :=
        (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
      exact hcmp.trans hp
    
    ∃ z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
      (z0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun x => max (u0 x) c-H) ∧
      ∃ z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpH hbt z0 (fun _ _ _ => 0) z ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), c ≤ H+z t x ∧ H+z t x ≤ H) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          H+z (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = max (u0 x) c) := by
  dsimp only
  have hpH : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact ((div_lt_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)+2)
      (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr (by nlinarith)).trans hp
  have _ := hp2
  have _ := hc
  let μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
  have hm : MemLp (fun x => max (u0 x) c-H) 2 μ := by
    have he : (fun x => max (u0 x) c-H) =
        (fun x => max (u0 x-c) 0 + c-H) := by
      funext x
      by_cases hx : u0 x ≤ c
      · rw [max_eq_right hx, max_eq_right (sub_nonpos.mpr hx)]
        ring
      · rw [max_eq_left (le_of_not_ge hx), max_eq_left (sub_nonneg.mpr (le_of_not_ge hx))]
        ring
    rw [he]
    exact ((hu0.sub (memLp_const c)).pos_part.add (memLp_const c)).sub (memLp_const H)
  let z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) := hm.toLp _
  have hz0 : (z0 : PParabolic.Space n → ℝ) =ᵐ[μ] (fun x => max (u0 x) c-H) := hm.coeFn_toLp
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (n := n) R) b T 0
      (fun _ _ _ => 0) :=
    ⟨⟨fun _ => measurable_const.nullMeasurable,
      Filter.Eventually.of_forall fun _ => continuous_const⟩,
      Filter.Eventually.of_forall fun _ => ⟨fun _ => by simp only [abs_zero, le_refl], antitone_const⟩⟩
  obtain ⟨z, hz, _, _⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution
    n hn p hpH (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) b T hbt 0 _ hg z0
  have hneg : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpH hbt (-z0) (fun _ _ _ => 0) (-z) := by
    simpa only [neg_zero] using hz.neg hpH hbt
  have hi : ∀ᵐ x ∂μ, 0 ≤ (-z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) x ∧
      (-z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) x ≤ H-c := by
    filter_upwards [hz0, hbound, Lp.coeFn_neg z0] with x hx hb hxneg
    rw [hxneg, Pi.neg_apply, hx]
    constructor
    · exact neg_nonneg.mpr (sub_nonpos.mpr (max_le hb.2 hcH.le))
    · have hh := le_max_right (u0 x) c
      linarith only [hh]
  have hr := hneg.interval_invariant hpH hbt hg hi
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => le_rfl)
  refine ⟨z0, hz0, z, hz, ?_, ?_⟩
  · intro t
    filter_upwards [hr t, Lp.coeFn_neg (z t)] with x hx he
    change (-z t : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) x = _ at he
    simp only [ContinuousMap.neg_apply] at hx
    rw [he, Pi.neg_apply] at hx
    constructor <;> linarith only [hx.1, hx.2]
  · rw [hz.1]
    filter_upwards [hz0] with x hx
    rw [hx]
    ring
-- END DECLARATION exists_shifted_excess_comparison
end Wiener.Necessity


namespace Wiener.Necessity

-- BEGIN DECLARATION exists_excess_comparison_terminal_bound
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_excess_comparison_terminal_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (theta : ℝ) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R b T c H : ℝ), 0 < R → ∀ hT : 0 < T,
      0 ≤ c → c < H → ∀ (u0 : PParabolic.Space n → ℝ),
      MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ u0 x ∧ u0 x ≤ H) →
      let hpH : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ)+1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ)+2 := by positivity
        have hcmp : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp
    
      ∃ z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
        (z0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (fun x => max (u0 x) c-H) ∧
      ∃ z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b (b+T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpH (lt_add_of_pos_right b hT)
            z0 (fun _ _ _ => 0) z ∧
        (∫ x in PParabolic.euclideanBall R, H+z0 x-c) =
          (∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0) ∧
        (let lambda := (n : ℝ)*(p.val-2)+p.val
         let E0 := ∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0
         let cplus := c+C*(T^(-(n:ℝ)/lambda)*E0^(p.val/lambda)+
           (T/R^p.val)^(1/(2-p.val)))
         (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (theta*R)),
           H+z (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hT)) x ≤ cplus) ∧
         (∀ V : PParabolic.Space n → ℝ, ContinuousOn V (PParabolic.euclideanBall (theta*R)) →
           V =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (theta*R))]
             (fun x => H+z (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hT)) x) →
           ∀ x ∈ PParabolic.euclideanBall (theta*R), V x ≤ cplus)) := by
  obtain ⟨C, hC, hsmooth⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_terminal_smoothing_constant
    n hn p hp hp2 theta htheta0 htheta1
  refine ⟨C, hC, ?_⟩
  intro R b T c H hR hT hc hcH u0 hu0 hbound
  dsimp only
  have hbt : b < b+T := lt_add_of_pos_right b hT
  obtain ⟨z0, hz0, z, hz, hbnd, _⟩ := PParabolic.Regularity.Internal.Necessity.exists_shifted_excess_comparison
    n hn p hp hp2 R hR b (b+T) hbt c H hc hcH u0 hu0 hbound
  let μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
  let k : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R) := PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := μ) (H-c)
  have hk : (k : PParabolic.Space n → ℝ) =ᵐ[μ] (fun _ => H-c) := PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold _
  let P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b (b+T) := z + ContinuousMap.const _ k
  have hP (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T)) :
      (P t : PParabolic.Space n → ℝ) =ᵐ[μ] (fun x => H+z t x-c) := by
    filter_upwards [Lp.coeFn_add (z t) k, hk] with x hx hy
    change (z t+k : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) x = _
    rw [hx, Pi.add_apply, hy]
    ring
  obtain ⟨Z,d,hE⟩ := hz.2
  obtain ⟨u,g,hraw,hshare⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_of_evolutionWitness
    hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) _ hbt z Z d hE
  let U : PParabolic.Space n × ℝ → ℝ := fun y => u y+(H-c)
  have hU := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := hraw) (H-c))
  have hshareP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+T),
      (fun x => U (x,t.val)) =ᵐ[μ] (P.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hshare] with t ht
    filter_upwards [ht.1, hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hy
    change u (x,t.val)+(H-c) = _
    change u (x,t.val)+(H-c) = P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
    change u (x,t.val) = z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x at hx
    rw [hy, hx]
    ring
  have hmap : MeasurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := b+T))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b (b+T))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b (b+T)) :=
    ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b (b+T)).measurable,
      PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure (PParabolic.euclideanBall R) b (b+T)⟩
  have hmeas : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b+T) => U (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b (b+T)) :=
    hU.value_aestronglyMeasurable.comp_measurePreserving hmap
  have hPrange (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T)) :
      ∀ᵐ x ∂μ, 0 ≤ P t x ∧ P t x ≤ H-c := by
    filter_upwards [hbnd t, hP t] with x hx hy
    rw [hy]
    constructor <;> linarith only [hx.1,hx.2]
  have hrange := PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices (PParabolic.Analysis.isBounded_euclideanBall R)
    P (H-c) hmeas hshareP (Eventually.of_forall fun t => hPrange (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hrawRange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b (b+T),
      0 ≤ U y ∧ U y ≤ H-c :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := PParabolic.euclideanBall R)
      (b := b) (T := b+T) (P := fun y => 0 ≤ U y ∧ U y ≤ H-c)).mp hrange
  have htrace := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.initial_L1_trace_of_HPath
    (PParabolic.Analysis.isBounded_euclideanBall R) hbt P U hshareP
  have hmass : (∫ x in PParabolic.euclideanBall R, H+z0 x-c) =
      ∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0 := by
    apply integral_congr_ae
    filter_upwards [hz0] with x hx
    rw [hx]
    by_cases hu : u0 x ≤ c
    · rw [max_eq_right hu, max_eq_right (sub_nonpos.mpr hu)]
      ring
    · rw [max_eq_left (le_of_not_ge hu), max_eq_left (sub_nonneg.mpr (le_of_not_ge hu))]
      ring
  have hmassP : (∫ x in PParabolic.euclideanBall R, P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) =
      ∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0 := by
    calc
      _ = ∫ x in PParabolic.euclideanBall R, H+z (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x-c := integral_congr_ae (hP _)
      _ = ∫ x in PParabolic.euclideanBall R, H+z0 x-c := by rw [hz.1]
      _ = _ := hmass
  have hs := hsmooth (PParabolic.euclideanBall R) 0 b R T U g (H-c)
    (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) P hR hT
    (by rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero])
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hU)
    (sub_pos.mpr hcH).le
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      hrawRange.mono (fun _ hy => (abs_of_nonneg hy.1).trans_le hy.2))
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hrawRange.mono (fun _ hy => hy.1))
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      (Lp.memLp (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt))).integrable (by norm_num))
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using htrace)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hshareP)
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero, PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero, hmassP] at hs
  have hsmall : PParabolic.euclideanBall (n := n) (theta*R) ⊆ PParabolic.euclideanBall R := by
    intro x hx
    exact lt_trans (show PParabolic.spatialLength x < theta*R from hx)
      (by nlinarith only [htheta1, hR])
  have hterm : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (theta*R)),
      H+z (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x ≤
        c+C*(T^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) *
          (∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0)^(p.val/((n:ℝ)*(p.val-2)+p.val))+
          (T/R^p.val)^(1/(2-p.val))) := by
    filter_upwards [hs, ae_mono (Measure.restrict_mono hsmall le_rfl) (hP (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))] with x hx hy
    have hlambda : PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val = (n:ℝ)*(p.val-2)+p.val := by
      unfold PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda
      ring
    rw [hlambda] at hx
    linarith only [hx,hy]
  refine ⟨z0,hz0,z,hz,hmass,hterm,?_⟩
  intro V hV hVeq
  apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae (μ := (volume : Measure (PParabolic.Space n)))
    (PParabolic.Analysis.isOpen_euclideanBall _) hV
  filter_upwards [hVeq,hterm] with x hx hy
  exact hx.trans_le hy
-- END DECLARATION exists_excess_comparison_terminal_bound
end Wiener.Necessity
