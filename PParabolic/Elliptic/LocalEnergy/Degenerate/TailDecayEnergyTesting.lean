/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.LocalEnergy.Degenerate.TailDecay
public import PParabolic.Equation.Evolution.PositivePartEnergyComparison
public import PParabolic.Equation.Evolution.PositivePartTestAdapter
public import PParabolic.Regularity.Singular.Comparison.OrderedLateral
public import PParabolic.Regularity.Singular.Lower.BallBoundary
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate


@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Degenerate
open Wiener.Evolution Wiener.Replacement Wiener.LocalEnergy.Singular

/-- Apply the registered source positive-part energy theorem to a homogeneous
zero-trace evolution and a nonnegative forced full-energy barrier. This builds
the required `OriginalData`: the positive-part Dirichlet profile,
representative identities, weak time derivatives, difference inequality, and
nonpositive dual forcing are all derived from the two source equations. -/
private theorem tail_decay_external_energy_comparison_of_witnesses
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ}
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hbt : b < T)
    (uPath : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) uPath zu du)
    (vPath : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp vPath zv dv)
    (g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hforced : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp g zv dv)
    (hforce : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ g (x,t))
    (hvnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ vPath.interior t x)
    (hinitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ vPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ‖Lp.posPart ((uPath-vPath) t)‖ = 0 ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, uPath t x ≤ vPath t x := by
  let u : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t =>
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zu t)
  let K : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
  let F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun _ => 0
  let J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb :=
    ⟨PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp,
      fun z => PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp z⟩

  have huFull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp uPath u du :=
    hu.toFullEnergyWitness hp
  have huMem := huFull.1
  have hvMem := hv.1
  have hdu : MemLp du p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := huFull.2.1
  have hdv : MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hv.2.1
  have huRep := huFull.2.2.1
  have hvRep := hv.2.2.1

  have hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact memLp_const (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)

  have hweakU : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J uPath du := by
    intro z φ hφ hc hs
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative, J] using
      hu.2.2.2.1 z φ hφ hc hs
  have hweakV : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J vPath dv := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative, J] using
      hv.2.2.2

  obtain ⟨w, hw, hwpath, _hwgrad⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_zeroDirichlet_full_positivePart
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      hp hu hv hvnonneg

  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      J.toValue (w t) = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior (uPath-vPath) t) := by
    filter_upwards [hwpath] with t ht
    have hJ : J.toValue (w t) = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) := by
      apply Lp.ext
      exact (J.value_ae (w t)).trans ((w t).toValueLp_ae hp).symm
    have hzero : Lp.posPart ((uPath-vPath).interior t - 0) =
        Lp.posPart ((uPath-vPath).interior t) := by
      congr 1
      simp
    exact hJ.trans (ht.trans hzero)

  have hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (w t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => max ((u t).val.fst x - (zv t).val.fst x) 0 := by
    filter_upwards [hshared, huRep, hvRep] with t ht huτ hvτ
    filter_upwards [J.value_ae (w t), Lp.coeFn_posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior (uPath-vPath) t),
      Lp.coeFn_sub (PParabolic.FunctionSpaces.Evolution.HPath.interior uPath t) (PParabolic.FunctionSpaces.Evolution.HPath.interior vPath t), huτ, hvτ]
      with x hj hp hsub huval hvval
    calc
      (w t).scalarLp x = J.toValue (w t) x := hj.symm
      _ = Lp.posPart (PParabolic.FunctionSpaces.Evolution.HPath.interior (uPath-vPath) t) x :=
        congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => q x) ht
      _ = max (PParabolic.FunctionSpaces.Evolution.HPath.interior (uPath-vPath) t x) 0 := hp
      _ = max ((PParabolic.FunctionSpaces.Evolution.HPath.interior uPath t x) - PParabolic.FunctionSpaces.Evolution.HPath.interior vPath t x) 0 := by
        have hpathsub : PParabolic.FunctionSpaces.Evolution.HPath.interior (uPath-vPath) t =
            PParabolic.FunctionSpaces.Evolution.HPath.interior uPath t - PParabolic.FunctionSpaces.Evolution.HPath.interior vPath t := by
          simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
        rw [hpathsub, hsub]
        simp only [Pi.sub_apply]
      _ = max ((u t).val.fst x - (zv t).val.fst x) 0 := by
        rw [huval, hvval]

  have hsign : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) →
      (du t - dv t) z + K
        (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd - PParabolic.Equation.Internal.pFluxLp p (zv t).val.snd) z ≤ 0 := by
    filter_upwards [hu.2.2.2.2, hforced, hforce] with t huEq hvEq hgt
    intro z hz
    have hzValue : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp z : PParabolic.Space n → ℝ) x := by
      filter_upwards [z.toValueLp_ae hp, hz] with x hzx hscalar
      rw [hzx]
      exact hscalar
    have hnonneg : 0 ≤ ∫ x, g (x,t) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp z) x ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      integral_nonneg_of_ae (by filter_upwards [hgt, hzValue] with x hg hz; exact mul_nonneg hg hz)
    have hKu : K (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd) z =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) (z.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      change PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
        (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd) z = _
      rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
      apply integral_congr_ae
      filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (u t).val.snd] with x hx
      rw [hx]
    have hKv : K (PParabolic.Equation.Internal.pFluxLp p (zv t).val.snd) z =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x)) (z.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      change PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
        (PParabolic.Equation.Internal.pFluxLp p (zv t).val.snd) z = _
      rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
      apply integral_congr_ae
      filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (zv t).val.snd] with x hx
      rw [hx]
    have hUeq := huEq z
    have hVeq := hvEq z
    have hUzero : du t z + ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((u t).val.snd x)) (z.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D = 0 := by
      simpa [u, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using hUeq
    have hsum : (du t - dv t) z +
        K (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd - PParabolic.Equation.Internal.pFluxLp p (zv t).val.snd) z =
        (du t z + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) (z.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          (dv t z + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x)) (z.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      simp only [sub_apply, map_sub]
      rw [hKu, hKv]
      ring
    have hres : (du t z + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x))
        (z.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        (dv t z + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x))
          (z.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -(∫ x, g (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp z) x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [hUzero, hVeq]
      ring
    rw [hsum, hres]
    exact neg_nonpos.mpr hnonneg

  have hineq : PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality u zv du dv F := by
    exact PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.compactSmoothDifferenceInequality_of_dual_sign
      u zv du dv huMem hvMem hdu hdv hsign

  have henergy := PParabolic.Equation.Internal.Evolution.external_positive_part_energy hl hbt J uPath vPath u zv du dv F w
    huMem hvMem hdu hdv hF hw huRep hvRep hweakU hweakV hvalue hineq
  have hinitialPos : Lp.posPart
      (uPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-vPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePart_sub_eq_zero_iff _ _).2 hinitial
  have hforceNonpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) → F t z ≤ 0 := by
    filter_upwards [] with t
    intro z hz
    simp [F]
  exact (henergy.2.2.2 hforceNonpos (Or.inl hinitialPos)).1


theorem _root_.PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tail_source_amplitude_nonneg
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R c a : ℝ)
    (hR : 0 < R) (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p R c a f) : 0 ≤ a := by
  rcases hsource with ⟨G, hlocal, hgrad, heq, hbound, hprofiles⟩
  by_contra hna
  have han : a < 0 := lt_of_not_ge hna
  let b : ℝ := c + 1
  let T : ℝ := c + 2
  have hcb : c < b := by dsimp [b]; linarith
  have hbt : b < T := by dsimp [b, T]; linarith
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  have hsubset : PParabolic.spaceTimeCylinder D b T ⊆ D ×ˢ Ioi c := by
    intro y hy
    exact ⟨hy.1, lt_trans hcb hy.2.1⟩
  have hboundC : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ f y ∧ f y ≤ a := by
    rw [PParabolic.Regularity.LocalEnergy.Moser.cylinderMeasure_eq_volume_restrict]
    exact ae_mono (Measure.restrict_mono hsubset le_rfl) hbound
  have hfalse : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, False := by
    filter_upwards [hboundC] with y hy
    linarith
  have hzero : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T Set.univ = 0 := by
    simpa using (ae_iff.mp hfalse)
  have hpositive := PParabolic.Regularity.LocalEnergy.Moser.ball_cylinderMeasure_univ_pos
    (n := n) hR hbt
  exact (ne_of_gt hpositive) hzero

/-- The source-only singular finite-horizon estimate retains the raw identity
with `f`. The amplitude bound `a+1` is positive even when the source bound is
zero, and the singular ODE extinguishes in finite time. -/
private theorem OriginalTailZeroLateralData.external_singular_torsion_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hp2 : p.val < 2)
    (R R₁ c a : ℝ) (hR : 0 < R) (hR₁ : R < R₁)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p R c a f)
    (b T : ℝ) (hcb : c < b) (hbt : b < T) :
    let hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
      PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
    let B : ℝ → ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude hn p hp2 R R₁ (a+1) b hR hR₁
      (by have h := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tail_source_amplitude_nonneg hn p R c a hR f hsource; linarith)
    ∃ u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R),
    ∃ uPath : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T,
      uPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u₀ ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpEnergy hbt u₀ (fun _ _ _ => 0) uPath ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ∀ ht : t ∈ Ioo b T,
          (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior uPath ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ)) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        uPath t x ≤ B t.val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by
  intro hpEnergy B
  have ha : 0 ≤ a := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tail_source_amplitude_nonneg hn p R c a hR f hsource
  have hdata := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData.toEvolutionHorizonData
    hn p R c a hR hpEnergy f hsource
  rcases hdata b hcb with ⟨u₀, hu₀, hHorizons⟩
  rcases hHorizons T hbt with ⟨uPath, hsol, hraw⟩
  rcases hsol with ⟨hinit, zu, du, huWitness⟩
  let M : ℝ := R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let m : ℝ := M - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  have hM : 0 < M := Real.rpow_pos_of_pos (lt_trans hR hR₁) _
  have hk : 0 < PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad_pos hn p
  have hm : 0 < m := by
    dsimp [m, M]
    exact sub_pos.mpr (Real.rpow_lt_rpow hR.le hR₁
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  have hA : 0 ≤ (a+1) / m := div_nonneg (by linarith) hm.le
  let B0 : ℝ → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) ((a+1) / m)
    hM hk hA b
  have hB : B0 = B := by
    funext t
    simp [B, B0, PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude, M, m]
  obtain ⟨vPath, hbarrier, zv, dv, hfull, hforced, hforcing⟩ :=
    PParabolic.Elliptic.Internal.LocalEnergy.Singular.singular_barrier_energy_arbitrary_radius hn p hp2 hpEnergy R R₁ (a+1) b T
      hR hR₁ (by linarith) hbt
  let g : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
    PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * B0 y.2.val ^ (p.val - 1) *
      (1 - PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ y.1 / M)
  have hforced' : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpEnergy g zv dv := by
    simpa [g, B0, M, m] using hforced
  have hforce : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ g (x,t) := by
    simpa only [g] using hforcing
  have hvnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ vPath.interior t x := by
    filter_upwards with t
    have hBt : 0 ≤ B0 t.val :=
      PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_nonneg p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) ((a+1) / m)
        hM hk hA b t.val
    filter_upwards [hbarrier (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet]
        with x hbx hx
    change 0 ≤ vPath (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
    rw [hbx]
    exact mul_nonneg hBt
      (le_trans hm.le (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hR₁ hx).1)
  have hBinitial : B0 b = (a+1) / m :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.singularAmplitude_initial p hp2 M (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) ((a+1) / m) hM hk hA b
  have hbarrierInitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      a ≤ vPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    filter_upwards [hbarrier (PParabolic.FunctionSpaces.Evolution.initialTime hbt),
      ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet]
        with x hbx hx
    rw [hbx]
    change a ≤ B0 (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x
    have hBi : B0 (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val = (a+1) / m := by
      simpa only [show (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val = b from rfl] using hBinitial
    calc
      a ≤ a+1 := by linarith
      _ = ((a+1) / m) * m := by field_simp [hm.ne']
      _ ≤ ((a+1) / m) * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x :=
        mul_le_mul_of_nonneg_left (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hR₁ hx).1
          (div_nonneg (by linarith) hm.le)
      _ = B0 (PParabolic.FunctionSpaces.Evolution.initialTime hbt).val * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by rw [hBi]
  have hinitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      uPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ vPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    filter_upwards [hu₀, hbarrierInitial] with x hu₀x hvx
    rw [hinit]
    exact hu₀x.2.trans hvx
  have hsolSource : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpEnergy hbt u₀ (fun _ _ _ => 0) uPath :=
    ⟨hinit, zu, du, huWitness⟩
  have hcomp := tail_decay_external_energy_comparison_of_witnesses
    (n := n) hn p (D := PParabolic.euclideanBall (n := n) R)
    (ho := PParabolic.Analysis.isOpen_euclideanBall R) (hb := PParabolic.Analysis.isBounded_euclideanBall R)
    hpEnergy (b := b) (T := T)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    hbt uPath zu du huWitness vPath zv dv hfull g hforced' hforce hvnonneg hinitial
  refine ⟨u₀, uPath, hinit, hsolSource, hraw, ?_⟩
  intro t
  filter_upwards [(hcomp t).2, hbarrier t] with x hle hbv
  rw [hbv] at hle
  simpa [B, B0, hB, PParabolic.Elliptic.Internal.LocalEnergy.Singular.singularTailAmplitude] using hle

private theorem tail_degenerate_external_energy_comparison_of_pos
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpDegenerate : 2 < p.val)
    (hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {R R₁ c T : ℝ} (hR : 0 < R) (hRR₁ : R < R₁) (hcT : c < T)
    (a : ℝ) (ha : 0 ≤ a) (u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) c T)
    (hsource : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpEnergy hcT u₀ (fun _ _ _ => 0) u)
    (hu₀ : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ u₀ x ∧ u₀ x ≤ a) :
    let C : ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p
    let m : ℝ := C * (R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p - R ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p)
    let M : ℝ := C * R₁ ^ PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let A : ℝ := (a+1) / m
    let B : ℝ → ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M 1 A c
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      u t x ≤ B t.val * PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R₁ 1 x := by
  let C : ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p
  let d : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
  let gap : ℝ := R₁ ^ d - R ^ d
  let m : ℝ := C * gap
  let M : ℝ := C * R₁ ^ d
  let A : ℝ := (a+1) / m
  let S : PParabolic.Space n → ℝ := PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R₁ 1
  let B : ℝ → ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M 1 A c
  let θ : ℝ → ℝ := fun t => 2 * (t-c) / (1+(t-c)^2)
  let G : ℝ → ℝ := fun t => -(1/M) * θ t * B t ^ (p.val-1)
  let D := PParabolic.euclideanBall (n := n) R
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  rcases hsource with ⟨hinit, zuU, duU, hEvolution⟩
  have hR₁ : 0 < R₁ := by linarith
  have hC : 0 < C := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant_pos hn p
  have hd : 0 < d := lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)
  have hgap : 0 < gap := by
    dsimp [gap, d]
    exact sub_pos.mpr (Real.rpow_lt_rpow hR.le hRR₁
      (lt_trans zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower_gt_one p)))
  have hm : 0 < m := by dsimp [m]; exact mul_pos hC hgap
  have hM : 0 < M := by dsimp [M]; exact mul_pos hC (Real.rpow_pos_of_pos hR₁ _)
  have hA : 0 < A := by dsimp [A]; exact div_pos (by linarith) hm
  have hprofile (x : PParabolic.Space n) : S x = C * PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile p R₁ x := by
    simp [S, C, PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile, PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower]
  have hprofileBounds {x : PParabolic.Space n} (hx : x ∈ D) :
      m ≤ S x ∧ S x ≤ M := by
    rw [hprofile]
    have hbnds := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionProfile_bounds p hR hRR₁ hx
    constructor
    · dsimp [m, gap]
      exact mul_le_mul_of_nonneg_left hbnds.1 hC.le
    · dsimp [M]
      exact mul_le_mul_of_nonneg_left hbnds.2 hC.le
  have hBcont : Continuous B :=
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_continuous p M 1 A c hpDegenerate hM (by norm_num) hA
  have hden : Continuous (fun t : ℝ => 1 + (t-c)^2) := by fun_prop
  have htheta : Continuous θ := by
    dsimp [θ]
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div hden
      (fun t => by positivity)
  have hGcont : Continuous G := by
    have hpow : Continuous (fun t : ℝ => B t ^ (p.val-1)) :=
      hBcont.rpow_const (fun _ => Or.inr (sub_pos.mpr p.one_lt).le)
    change Continuous (fun t : ℝ => (-(1/M) * θ t) * B t ^ (p.val-1))
    exact (continuous_const.mul htheta).mul hpow
  have hBderiv (t : ℝ) : HasDerivAt B (G t) t := by
    dsimp [B, G, θ]
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_hasDerivAt p M 1 A c t hpDegenerate hM
        (by norm_num) hA
  let H := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.c1W1p p ho hb S (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R₁ 1)
  let Z := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p ho H
  let hL2 := PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_of_continuous_bounded ho hb
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R₁ 1).continuous 2
  let Fclass : PParabolic.FunctionSpaces.ValueLp D := hL2.toLp S
  have hZ : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] Fclass :=
    (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p ho H).trans hL2.coeFn_toLp.symm
  let v : PParabolic.FunctionSpaces.Evolution.HPath D c T := PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath B hBcont Fclass
  let z : PParabolic.FunctionSpaces.Evolution.Time c T → PParabolic.Sobolev p ho := fun t => B t.val • Z
  let du : PParabolic.FunctionSpaces.Evolution.Time c T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun t => G t.val • PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hpEnergy Fclass
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hpEnergy v z du :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath_fullEnergyWitness hpEnergy Fclass Z hZ hBcont hBderiv hGcont
  have hv (t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T) : (v t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => B t.val * S x := by
    filter_upwards [Lp.coeFn_smul (B t.val) Fclass, hL2.coeFn_toLp] with x hx hy
    change (B t.val • Fclass : PParabolic.FunctionSpaces.ValueLp D) x = _
    rw [hx, Pi.smul_apply, hy, smul_eq_mul]
  have hforce : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hpEnergy
      (fun y => B y.2.val ^ (p.val-1) * (1 - θ y.2.val * S y.1 / M)) z du := by
    filter_upwards with t
    intro w
    obtain ⟨w₁,hvalueW,hgradW⟩ := w.toClass.property
    have hstationary := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_weak_equation hn p ho hb R₁ 1 (by norm_num) w₁
    have hvalueZ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p ho H
    have hgradZ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_gradient p ho H
    have hgradTest : (fun x => PParabolic.HilbertVec.ofVec (w₁.grad x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        w.gradientLp := hgradW.symm
    have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) (w.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) = B t.val ^ (p.val-1) *
          (∫ x in D, inner ℝ
            (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)))
            (PParabolic.HilbertVec.ofVec (w₁.grad x))) := by
      calc
        _ = ∫ x, B t.val ^ (p.val-1) * inner ℝ
            (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)))
            (PParabolic.HilbertVec.ofVec (w₁.grad x)) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_smul (B t.val) Z.val.snd, hgradZ,
            hgradTest] with x hz hx hy
          change inner ℝ (PParabolic.Equation.pFlux p ((B t.val • Z.val.snd) x)) _ = _
          rw [hz, Pi.smul_apply, hx, hy,
            PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg p ((PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_pos p M 1 A c t
              hpDegenerate hM (by norm_num) hA).le)]
          simp only [inner_smul_left, conj_trivial]
          dsimp [B]
        _ = B t.val ^ (p.val-1) *
              (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.HilbertVec.ofVec (H.grad x)))
                (PParabolic.HilbertVec.ofVec (w₁.grad x))) := by
          rw [integral_const_mul]
    have hvalueS : inner ℝ Fclass ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy)) =
        ∫ x in D, S x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy x) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hL2.coeFn_toLp] with x hx
      rw [hx]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hvalueTest : (∫ x in D, w₁.toFun x) =
        ∫ x in D, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy x) := by
      apply integral_congr_ae
      exact hvalueW.symm.trans (w.toValueLp_ae hpEnergy).symm
    have hdual : du t w = G t.val * (∫ x in D, S x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy x)) := by
      change G t.val * inner ℝ Fclass ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy)) = _
      rw [hvalueS]
    have hFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hb.measure_lt_top⟩
    let W : PParabolic.Space n → ℝ := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy)
    have hIW : Integrable W (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy))).integrable (by norm_num)
    have hIS : Integrable (fun x => S x * W x) (PParabolic.FunctionSpaces.spatialMeasure D) :=
      hL2.integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hpEnergy)))
    have hcalc :
        (∫ x, B t.val ^ (p.val-1) * (1 - θ t.val * S x / M) * W x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          B t.val ^ (p.val-1) * (∫ x, W x ∂PParabolic.FunctionSpaces.spatialMeasure D) +
            G t.val * (∫ x, S x * W x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      calc
        _ = ∫ x, (B t.val ^ (p.val-1) * W x -
            (B t.val ^ (p.val-1) * θ t.val / M) * (S x * W x))
              ∂PParabolic.FunctionSpaces.spatialMeasure D := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by ring
        _ = (∫ x, B t.val ^ (p.val-1) * W x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
            (∫ x, (B t.val ^ (p.val-1) * θ t.val / M) * (S x * W x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
          rw [integral_sub (hIW.const_mul _) (hIS.const_mul _)]
        _ = _ := by
          rw [integral_const_mul, integral_const_mul]
          dsimp [G]
          ring
    calc
      _ = G t.val * (∫ x, S x * W x ∂PParabolic.FunctionSpaces.spatialMeasure D) +
          B t.val ^ (p.val-1) * (∫ x, W x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
        rw [hdual, hflux, hstationary, hvalueTest, one_mul]
      _ = ∫ x, B t.val ^ (p.val-1) *
          (1 - θ t.val * S x / M) * W x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        rw [add_comm]
        exact hcalc.symm
  have hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ v.interior t x := by
    filter_upwards with t
    filter_upwards [ae_restrict_mem ho.measurableSet, hv (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hxD hxv
    change 0 ≤ v (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
    rw [hxv]
    exact mul_nonneg (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_pos p M 1 A c t hpDegenerate hM
      (by norm_num) hA).le (le_trans hm.le (hprofileBounds hxD).1)
  have hinitialOrder : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u (PParabolic.FunctionSpaces.Evolution.initialTime hcT) x ≤ v (PParabolic.FunctionSpaces.Evolution.initialTime hcT) x := by
    filter_upwards [hu₀, ae_restrict_mem ho.measurableSet, hv (PParabolic.FunctionSpaces.Evolution.initialTime hcT)]
      with x hdata hxD hxv
    have hBc : B (PParabolic.FunctionSpaces.Evolution.initialTime hcT).val = A := by
      simpa only [PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val] using
        (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_initial p M 1 A c hpDegenerate hM
          (by norm_num) hA)
    have hinitx : u (PParabolic.FunctionSpaces.Evolution.initialTime hcT) x = u₀ x :=
      congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => q x) hinit
    rw [hxv, hBc, hinitx]
    have hAm : A * m = a+1 := by dsimp [A]; field_simp [hm.ne']
    calc
      u₀ x ≤ a := hdata.2
      _ ≤ a+1 := by linarith
      _ = A * m := hAm.symm
      _ ≤ A * S x := mul_le_mul_of_nonneg_left (hprofileBounds hxD).1 hA.le
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T → ℝ := fun y =>
    B y.2.val ^ (p.val-1) * (1 - θ y.2.val * S y.1 / M)
  have hfcont : Continuous f := by
    have htimeB : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T => B y.2.val) :=
      hBcont.comp (continuous_subtype_val.comp continuous_snd)
    have htimeTheta : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T => θ y.2.val) :=
      htheta.comp (continuous_subtype_val.comp continuous_snd)
    have hspaceS : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T => S y.1) :=
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsion_contDiff_one p R₁ 1).continuous.comp continuous_fst
    have hpow : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time c T =>
        B y.2.val ^ (p.val-1)) := htimeB.rpow_const
          (fun _ => Or.inr (sub_pos.mpr p.one_lt).le)
    dsimp [f]
    exact hpow.mul (continuous_const.sub
      ((htimeTheta.mul hspaceS).div_const M))
  have hsign : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ f (x,t) := by
    filter_upwards with t
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hxD
    have hθ : 0 ≤ θ t.val ∧ θ t.val ≤ 1 :=
      PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayClock_slope_bounds (c := c) (t := t.val) t.property.1.le
    have hS : 0 ≤ S x := le_trans hm.le (hprofileBounds hxD).1
    have hθS : θ t.val * S x ≤ M := by
      calc
        θ t.val * S x ≤ 1 * S x :=
          mul_le_mul_of_nonneg_right hθ.2 hS
        _ ≤ M := by simpa using (hprofileBounds hxD).2
    have hfactor : 0 ≤ 1 - θ t.val * S x / M :=
      sub_nonneg.mpr ((div_le_one hM).2 hθS)
    dsimp [f]
    exact mul_nonneg (Real.rpow_nonneg
      (PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude_pos p M 1 A c t.val hpDegenerate hM (by norm_num) hA).le _)
      hfactor
  have hcmp := tail_decay_external_energy_comparison_of_witnesses
    (n := n) hn p (D := D) (ho := ho) (hb := hb) hpEnergy (b := c) (T := T)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    hcT u zuU duU hEvolution v z du hfull f hforce hsign hnonneg hinitialOrder
  change ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime c T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
    u t x ≤ B t.val * S x
  intro t
  filter_upwards [(hcmp t).2, hv t] with x hle hval
  rw [hval] at hle
  exact hle


/-- The source-only degenerate finite-horizon estimate retains the raw slice
identity with the original `f`. The ball barrier has height `(a+1)/m`. The
autonomous profile for `p > 2` is
`[A^(2-p) + (p-2)(t-b)/M]^(-1/(p-2))`; the logarithmic-clock profile has
derivative containing the factor
`2(t-b)/(1+(t-b)^2) ≤ 1`, so it remains a supersolution and still tends to
zero. It also takes the admissible positive upper bound `a+1`, including when
the source bound is zero. These choices change the barrier rate, while the
source conclusion asserts only decay to zero. -/
private theorem OriginalTailZeroLateralData.external_degenerate_torsion_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpDegenerate : 2 < p.val)
    (R R₁ c a : ℝ) (hR : 0 < R) (hRR₁ : R < R₁)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData hn p R c a f)
    (b T : ℝ) (hcb : c < b) (hbt : b < T) :
    let hpEnergy : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
      have hcrit : 2 * (n : ℝ) / ((n : ℝ) + 2) < 2 := by
        apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).2
        nlinarith
      exact lt_trans hcrit hpDegenerate
    let C : ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.ballTorsionConstant n p
    let d : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionPower p
    let m : ℝ := C * (R₁ ^ d - R ^ d)
    let M : ℝ := C * R₁ ^ d
    let A : ℝ := (a+1) / m
    let B : ℝ → ℝ := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tailDecayAmplitude p M 1 A b
    ∃ u₀ : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) R),
    ∃ uPath : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T,
      uPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u₀ ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpEnergy hbt u₀ (fun _ _ _ => 0) uPath ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ∀ ht : t ∈ Ioo b T,
          (fun x : PParabolic.Space n => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (PParabolic.FunctionSpaces.Evolution.HPath.interior uPath ⟨t,ht.1,ht.2⟩ : PParabolic.Space n → ℝ)) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        uPath t x ≤ B t.val * PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion p R₁ 1 x := by
  intro hpEnergy C d m M A B
  have hdata := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.OriginalTailZeroLateralData.toEvolutionHorizonData
    hn p R c a hR hpEnergy f hsource
  rcases hdata b hcb with ⟨u₀, hu₀, hHorizons⟩
  rcases hHorizons T hbt with ⟨uPath, hsol, hraw⟩
  have ha : 0 ≤ a := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.tail_source_amplitude_nonneg hn p R c a hR f hsource
  have hcomp := tail_degenerate_external_energy_comparison_of_pos
    hn p hpDegenerate hpEnergy hR hRR₁ hbt a ha u₀ uPath hsol hu₀
  refine ⟨u₀, uPath, ?_, hsol, hraw, ?_⟩
  · exact hsol.1
  · simpa [C, d, m, M, A, B, PParabolic.Elliptic.LocalEnergy.Degenerate.ballTorsion] using hcomp

end Wiener.LocalEnergy.Degenerate
end
