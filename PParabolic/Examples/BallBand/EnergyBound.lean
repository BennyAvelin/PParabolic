/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.ComparisonBounds
public import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
import PParabolic.Existence.Reaction.JointEnergyIdentity
import PParabolic.FunctionSpaces.Sobolev.SobolevFoundations.JointRepresentatives
import PParabolic.Equation.Weak.Basic.MeasureAdapters
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.BallBand
end Wiener.Examples.BallBand

public section
noncomputable section
open Set MeasureTheory Filter Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Examples.BallBand

private theorem energy_identity_bound_probe {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    (f : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hbt : b < T)
    (hEnergy : PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p f u U G)
    (hInitial : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (B : ℝ)
    (hWork : (∫ τ, ∫ x, f x τ (U (x,τ)) * U (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) ≤ B) :
    (∫ τ, ∫ x, ‖G (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) ≤ B := by
  have h := hEnergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hbt.le
  rw [hInitial, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, zero_add] at h
  have hn : 0 ≤ ‖u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)‖ ^ 2 / 2 := by positivity
  linarith

private theorem iterated_work_bound_probe {n : ℕ} (D : Set (PParabolic.Space n)) (b T a : ℝ)
    (f U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ U (x,t) ∧ U (x,t) ≤ a)
    (hf : ∀ z, 0 ≤ f z)
    (hfU : Integrable (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f z * U z)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hfI : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    (∫ t, ∫ x, f (x,t) * U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      a * (∫ t, ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hwi := hfU.integral_prod_right
  have hfi' := hfI.integral_prod_right
  have hfi := hfI.prod_left_ae
  have hprodAE := hfU.prod_left_ae
  have hinner : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫ x, f (x,t) * U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      a * (∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hU,hfi,hprodAE] with t htU htf hprod
    have hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ f (x,t) * U (x,t) := by
      filter_upwards [htU] with x hx
      exact mul_nonneg (hf (x,t)) hx.1
    have hle : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        f (x,t) * U (x,t) ≤ a * f (x,t) := by
      filter_upwards [htU] with x hx
      calc
        f (x,t) * U (x,t) ≤ f (x,t) * a :=
          mul_le_mul_of_nonneg_left hx.2 (hf (x,t))
        _ = a * f (x,t) := by ring
    have hright : Integrable (fun x => a * f (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D) := htf.const_mul a
    exact (integral_mono_of_nonneg hnonneg hright hle).trans_eq (by rw [integral_const_mul])
  have houter := integral_mono_ae hwi (hfi'.const_mul a) hinner
  simpa only [integral_const_mul] using houter

private theorem finite_horizon_energy_bound_probe {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ}
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hbt : b < T)
    (hEnergy : PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p (fun x t _ => f (x,t)) u U G)
    (hInitial : u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (a mass : ℝ)
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ U (x,t) ∧ U (x,t) ≤ a)
    (hf : ∀ z, 0 ≤ f z)
    (hfU : Integrable (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f z * U z)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hfI : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hmass : (∫ t, ∫ x, f (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = mass) :
    (∫ τ, ∫ x, ‖G (x,τ)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) ≤ a * mass := by
  have hworkFull := iterated_work_bound_probe D b T a f U hU hf hfU hfI
  rw [hmass] at hworkFull
  have hwi := hfU.integral_prod_right
  have hnonneg : 0 ≤ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => ∫ x, f (x,t) * U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hU] with t ht
    apply integral_nonneg_of_ae
    filter_upwards [ht] with x hx
    exact mul_nonneg (hf (x,t)) hx.1
  have hworkSlice : (∫ τ, ∫ x, f (x,τ) * U (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) ≤ a * mass := by
    have hmeasure : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
      exact Measure.restrict_le_self
    have hle := integral_mono_measure hmeasure hnonneg hwi
    exact hle.trans hworkFull
  exact energy_identity_bound_probe p (fun x τ _ => f (x,τ)) u U G hbt hEnergy
    hInitial (a*mass) (by simpa using hworkSlice)

private theorem source_mass_integral_probe {n : ℕ}
    (p a g r sigma : ℝ) (y : PParabolic.Space n) (D : Set (PParabolic.Space n)) (t₀ t₁ b T : ℝ)
    (_hρ : 0 < sigma * r) (_hM : 0 ≤ a ^ (p - 1) * g * r ^ (-p))
    (hD : PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r) ⊆ D)
    (hJ : Icc t₀ t₁ ⊆ Ioo b T) (hJlen : t₀ < t₁) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x : PParabolic.Space n,
      PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y (Icc t₀ t₁) (x,t.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (a ^ (p - 1) * g * r ^ (-p)) *
        (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r))).toReal * (t₁-t₀) := by
  classical
  let X : Set (PParabolic.Space n) := PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r)
  let S : Set (PParabolic.FunctionSpaces.Evolution.Time b T) := Subtype.val ⁻¹' Icc t₀ t₁
  let M : ℝ := a ^ (p - 1) * g * r ^ (-p)
  let fx : PParabolic.Space n → ℝ := X.indicator (fun _ => M)
  let gt : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := S.indicator (fun _ => (1:ℝ))
  have hXmeas : MeasurableSet X := PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (sigma*r) |>.measurableSet
  have hSmeas : MeasurableSet S := measurableSet_Icc.preimage measurable_subtype_coe
  have hformula : (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y (Icc t₀ t₁) (z.1,z.2.val)) =
      fun z => fx z.1 * gt z.2 := by
    funext z
    by_cases hx : PParabolic.spatialLength (z.1-y) < sigma*r
    · have hxX : z.1 ∈ X := by change PParabolic.spatialLength (z.1-y) < sigma*r; exact hx
      by_cases ht : z.2.val ∈ Icc t₀ t₁
      · have htS : z.2 ∈ S := ht
        simp [PParabolic.Examples.Internal.Examples.BallBand.ballBandSource, fx, gt, X, S, M, hx, ht, hxX, htS]
      · have htS : z.2 ∉ S := ht
        simp [PParabolic.Examples.Internal.Examples.BallBand.ballBandSource, fx, gt, X, S, M, hx, ht, hxX, htS]
    · have hxX : z.1 ∉ X := by
        intro hx'
        exact hx (by change PParabolic.spatialLength (z.1-y) < sigma*r at hx'; exact hx')
      by_cases ht : z.2.val ∈ Icc t₀ t₁
      · have htS : z.2 ∈ S := ht
        simp [PParabolic.Examples.Internal.Examples.BallBand.ballBandSource, fx, gt, X, S, M, hx, ht, hxX, htS]
      · have htS : z.2 ∉ S := ht
        simp [PParabolic.Examples.Internal.Examples.BallBand.ballBandSource, fx, gt, X, S, M, hx, ht, hxX, htS]
  have hnest : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x : PParabolic.Space n,
      PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y (Icc t₀ t₁) (x,t.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, fx x * gt t ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards with t
    apply integral_congr_ae
    filter_upwards with x
    exact congrFun hformula (x,t)
  rw [hnest]
  have hXint : (∫ x, fx x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      (volume X).toReal * M := by
    change (∫ x, X.indicator (fun _ => M) x ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    rw [integral_indicator_const M hXmeas]
    change (volume.restrict D).real X • M = _
    rw [measureReal_restrict_apply hXmeas]
    have hinter : X ∩ D = X := inter_eq_left.mpr hD
    rw [hinter]
    rfl
  have hSimage : Subtype.val '' S = Icc t₀ t₁ := by
    ext t
    constructor
    · rintro ⟨τ,hτ,rfl⟩
      exact hτ
    · intro ht
      exact ⟨⟨t,(hJ ht).1,(hJ ht).2⟩,ht,rfl⟩
  have hSmeasure : (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real S = t₁-t₀ := by
    change ENNReal.toReal (PParabolic.FunctionSpaces.Evolution.timeMeasure b T S) = t₁-t₀
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_apply b T S hSmeas, hSimage, Real.volume_Icc]
    simp [ENNReal.toReal_ofReal, hJlen.le]
  have hSint : (∫ t, gt t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = t₁-t₀ := by
    change (∫ t, S.indicator 1 t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
    calc
      (∫ t, S.indicator 1 t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = (PParabolic.FunctionSpaces.Evolution.timeMeasure b T).real S :=
        integral_indicator_one hSmeas
      _ = t₁-t₀ := hSmeasure
  calc
    (∫ t, ∫ x, fx x * gt t ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t, (∫ x, fx x ∂PParabolic.FunctionSpaces.spatialMeasure D) * gt t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
          apply integral_congr_ae
          filter_upwards with t
          rw [integral_mul_const]
    _ = (∫ x, fx x ∂PParabolic.FunctionSpaces.spatialMeasure D) * (∫ t, gt t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
          rw [integral_const_mul]
    _ = (volume X).toReal * M * (t₁-t₀) := by rw [hXint,hSint]
    _ = (a ^ (p - 1) * g * r ^ (-p)) *
        (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r))).toReal * (t₁-t₀) := by
          simp only [X, M]
          ring


private theorem coherent_energy_integral_bound_probe {n : ℕ} (p : PParabolic.Exponent)
    (R b c C : ℝ) (_hbc : b < c) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hHm : AEStronglyMeasurable H
      (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)))
    (hbound : ∀ T : ℝ, c < T → ∃ V : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T V G ∧
      H =ᵐ[volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)] G ∧
      (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T, ‖G y‖ ^ p.val) ≤ C) :
    Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi b)) ∧
    (∫ y in PParabolic.euclideanBall R ×ˢ Ioi b, ‖H y‖ ^ p.val) ≤ C := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioi b
  let Q : ℕ → Set (PParabolic.Space n × ℝ) := fun j => PParabolic.euclideanBall R ×ˢ Ioo b (c + (j:ℝ) + 1)
  let f : PParabolic.Space n × ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (‖H y‖ ^ p.val)
  have hQ (j : ℕ) : IsOpen (Q j) := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ (j : ℕ) : Q j ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hQm (j : ℕ) : MeasurableSet (Q j) := (hQ j).measurableSet
  have hQmono : Monotone Q := by
    intro i j hij z hz
    refine ⟨hz.1,hz.2.1,?_⟩
    have hNat : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast (Nat.add_le_add_right hij 1)
    have hupper : c + (i : ℝ) + 1 ≤ c + (j : ℝ) + 1 := by linarith
    exact lt_of_lt_of_le hz.2.2 hupper
  have hcover : ∀ᵐ z ∂volume.restrict Ω, ∃ j, z ∈ Q j := by
    filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi).measurableSet] with z hz
    obtain ⟨j,hj⟩ := exists_nat_gt (z.2-c)
    refine ⟨j,hz.1,hz.2,?_⟩
    linarith
  have hf : AEMeasurable f (volume.restrict Ω) := by
    exact ((Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hHm.norm).aemeasurable.ennreal_ofReal
  have hfinite (j : ℕ) :
      (∫⁻ y, f y ∂volume.restrict (Q j)) ≤ ENNReal.ofReal C := by
    have hbt : c < c + (j:ℝ) + 1 := by
      have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    obtain ⟨V,G,hE,hEq,hEbound⟩ := hbound _ hbt
    have hGint : Integrable (fun y => ‖G y‖ ^ p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b (c+(j:ℝ)+1)) := by
      have h := hE.gradient_memLp.integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      simpa only [PParabolic.Exponent.q_toReal] using h
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b (c+(j:ℝ)+1) =
        volume.restrict (Q j) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hGint' : Integrable (fun y => ‖G y‖ ^ p.val) (volume.restrict (Q j)) := by
      simpa only [hμ] using hGint
    have hEqPow : (fun y => ‖H y‖ ^ p.val) =ᵐ[volume.restrict (Q j)]
        (fun y => ‖G y‖ ^ p.val) := hEq.mono fun y hy =>
          congrArg (fun z : PParabolic.HilbertVec n => ‖z‖ ^ p.val) hy
    have hHpow : Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict (Q j)) :=
      hGint'.congr hEqPow.symm
    have hGbound : (∫ y in Q j, ‖G y‖ ^ p.val) ≤ C := by
      simpa [Q] using hEbound
    have hHbound : (∫ y in Q j, ‖H y‖ ^ p.val) ≤ C := by
      calc
        (∫ y in Q j, ‖H y‖ ^ p.val) = ∫ y in Q j, ‖G y‖ ^ p.val :=
          integral_congr_ae hEqPow
        _ ≤ C := hGbound
    have hnonneg : ∀ᵐ y ∂volume.restrict (Q j), 0 ≤ ‖H y‖ ^ p.val :=
      Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    have hlin :
        (∫⁻ y, ENNReal.ofReal (‖H y‖ ^ p.val) ∂volume.restrict (Q j)) =
          ENNReal.ofReal (∫ y in Q j, ‖H y‖ ^ p.val) :=
      (ofReal_integral_eq_lintegral_ofReal hHpow hnonneg).symm
    rw [hlin]
    exact ENNReal.ofReal_le_ofReal hHbound
  let q : ℕ → PParabolic.Space n × ℝ → ℝ≥0∞ := fun j => (Q j).indicator f
  have hqm (j : ℕ) : AEMeasurable (q j) (volume.restrict Ω) := hf.indicator (hQm j)
  have hqmono : ∀ x, Monotone (fun j => q j x) := by
    intro x i j hij
    by_cases hx : x ∈ Q i
    · have hxj := hQmono hij hx
      simp [q,hx,hxj]
    · simp only [q,Set.indicator_of_notMem hx]
      exact bot_le
  have hqeq : (fun x => ⨆ j, q j x) =ᵐ[volume.restrict Ω] f := by
    filter_upwards [hcover] with x hx
    apply le_antisymm
    · apply iSup_le
      intro j
      by_cases hj : x ∈ Q j <;> simp [q,hj]
    · obtain ⟨j,hj⟩ := hx
      exact le_iSup_of_le j (by simp [q,hj])
  have hglobal : (∫⁻ y, f y ∂volume.restrict Ω) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ y, ⨆ j, q j y ∂volume.restrict Ω := lintegral_congr_ae hqeq.symm
      _ = ⨆ j, ∫⁻ y, q j y ∂volume.restrict Ω := lintegral_iSup' hqm (Eventually.of_forall hqmono)
      _ = ⨆ j, ∫⁻ y, f y ∂volume.restrict (Q j) := by
        congr 1
        funext j
        rw [lintegral_indicator (hQm j), Measure.restrict_restrict_of_subset (hQΩ j)]
      _ ≤ _ := iSup_le hfinite
  have hC : 0 ≤ C := by
    obtain ⟨V,G,hE,_hEq,hEbound⟩ := hbound (c+1) (by linarith)
    exact (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _).trans hEbound
  have hfin : (∫⁻ y, f y ∂volume.restrict Ω) ≠ ⊤ :=
    ne_of_lt (hglobal.trans_lt ENNReal.ofReal_lt_top)
  have hnonneg : ∀ᵐ y ∂volume.restrict Ω, 0 ≤ ‖H y‖ ^ p.val :=
    Eventually.of_forall (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hmeas : AEStronglyMeasurable (fun y => ‖H y‖ ^ p.val) (volume.restrict Ω) :=
    (Real.continuous_rpow_const p.pos.le).comp_aestronglyMeasurable hHm.norm
  have hint := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hmeas hnonneg hfin
  have hreal : (∫ y in Ω, ‖H y‖ ^ p.val) ≤ C := by
    have hl := ofReal_integral_eq_lintegral_ofReal hint hnonneg
    rw [← hl] at hglobal
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hglobal
  exact ⟨hint,hreal⟩

/-- Extend a field on the actual interior time carrier by zero.
-/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.BallBand.ballBandExtendTime {n : ℕ} {b T : ℝ} {E : Type*} [Zero E]
    (F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E) : PParabolic.Space n × ℝ → E := fun z =>
  if ht : z.2 ∈ Ioo b T then F (z.1, ⟨z.2, ht⟩) else 0

/-- Assuming the radial integrability, nonnegativity, monotonicity, and weak
solution properties `staged_radial_profile` and the zero-data solution
`hsol`, this gives finite-horizon energy with the exact source mass. The
returned fields represent the specified source solution. The corresponding
theorem in `BallBand.Final` supplies this profile using `ball_band_radial_profile`
from `BallBand.RadialWeak`.
-/
private theorem ball_band_finite_energy
    (staged_radial_profile :
      ∀ {n : ℕ}, 2 ≤ n → (p : PParabolic.Exponent) → 1 < p.val → p.val < n →
      (r sigma g : ℝ) → 0 < r → 0 < sigma → sigma < 1 → 0 < g →
      (y : PParabolic.Space n) →
      (∀ x : PParabolic.Space n, IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r))
        (Set.Ioi (PParabolic.spatialLength (x-y)))) ∧
      (∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      (∀ x x', PParabolic.spatialLength (x-y) ≤ PParabolic.spatialLength (x'-y) →
        PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g))
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (L r s a : ℝ) (y : PParabolic.Space n) (t₀ t₁ : ℝ)
    (hL : 4 < L) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
    (ht : t₀ < t₁) (hJ : Icc t₀ t₁ ⊆ Ioo (-5*s) s)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ⊆ PParabolic.euclideanBall (n := n) (8*L*r))
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (T : ℝ) (hT : s < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L*r)) (-5*s) T)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r)) hp (by linarith)
      0 (fun x t _ => PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a
        (PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1)
        r sigma y (Icc t₀ t₁) (x,t.val)) u) :
    ∃ U : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (8*L*r)) (-5*s) T U G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5*s) T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))] u.interior t) ∧
      (∫ z in PParabolic.euclideanBall (8*L*r) ×ˢ Ioo (-5*s) T, ‖G z‖ ^ p.val) ≤
        a^p.val * PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1 * r^(-p.val) *
          (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r))).toReal * (t₁-t₀) := by
  classical
  let D := PParabolic.euclideanBall (n := n) (8*L*r)
  let b := -5*s
  let g := PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1
  let M := a ^ (p.val-1) * g * r ^ (-p.val)
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun z => PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y (Icc t₀ t₁) (z.1,z.2.val)
  have hbt : b < T := by dsimp [b]; linarith
  have hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall (8*L*r)
  let instSpatialFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let instProductFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hg : 0 < g := (PParabolic.Examples.Internal.Examples.g_ball_band_mass_constant p.val sigma hn p.one_lt hpUpper hsigma hsigma1).1
  have hballSource : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) ≤ sigma*r} ⊆
      PParabolic.euclideanBall (n := n) (8*L*r) := by
    rw [← PParabolic.Examples.closure_euclideanBallAt_eq y (mul_pos hsigma hr)]
    exact hball
  obtain ⟨_family,hreaction,_hsol0,_data,_uniq,_compat,_ball,_interval,hfdata,_outer,_global⟩ :=
    PParabolic.Examples.Internal.Examples.BallBand.exists_ball_band_source_solution hn p hp hpUpper hneq2 L r s sigma a g y t₀ t₁
      hL hr hs hsigma hsigma1 ha hg ht hJ hballSource
  obtain ⟨z,d,hW⟩ := hsol.2
  obtain ⟨U,G,hrep,hU2,hG,henergy⟩ := hW.exists_joint_energy_representatives hp hbt (hreaction T hbt)
  have hbound := PParabolic.Examples.Internal.Examples.BallBand.ball_band_comparison_bounds staged_radial_profile hn p hpc hpUpper hneq2
    sigma hsigma hsigma1 L r s a y t₀ t₁ hL hr hs ha ht hJ hball T hbt u hsol
  have hUsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ U (x,t) ∧ U (x,t) ≤ a := by
    filter_upwards [hrep.2.2] with t ht
    filter_upwards [ht.1,hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hbx
    rw [hx]
    exact ⟨hbx.1,hbx.2.1.trans hbx.2.2⟩
  have hUlow := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun _ => 0) U aestronglyMeasurable_const hrep.1 (hUsec.mono fun _ ht => ht.mono fun _ hx => hx.1)
  have hUhigh := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    U (fun _ => a) hrep.1 aestronglyMeasurable_const (hUsec.mono fun _ ht => ht.mono fun _ hx => hx.2)
  have hUp : MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply MemLp.of_bound hrep.1 a
    filter_upwards [hUlow,hUhigh] with z hlo hhi
    rw [Real.norm_eq_abs,abs_of_nonneg hlo]
    exact hhi
  have hfm : Measurable f := hfdata.1.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hfbound : ∀ z, ‖f z‖ ≤ M := by
    intro z
    have h := hfdata.2 (z.1,z.2.val)
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  have hfMem : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    MemLp.of_bound hfm.aestronglyMeasurable M (ae_of_all _ hfbound)
  have hfI : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := memLp_one_iff_integrable.mp
    (MemLp.of_bound hfm.aestronglyMeasurable M (ae_of_all _ hfbound))
  let instHolder : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hfU : Integrable (fun z => f z * U z) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hfMem.integrable_mul hUp
  have hmass := source_mass_integral_probe p.val a g r sigma y D t₀ t₁ b T
    (mul_pos hsigma hr) (by dsimp [g]; positivity)
    (fun x hx => hballSource (show PParabolic.spatialLength (x-y) ≤ sigma*r from (show PParabolic.spatialLength (x-y) < sigma*r from hx).le)) (fun t ht => ⟨(hJ ht).1,((hJ ht).2.trans hT)⟩) ht
  have hfinite := finite_horizon_energy_bound_probe p f u U G hbt henergy hsol.1
    a (M*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r))).toReal*(t₁-t₀)) hUsec
    (fun z => (hfdata.2 (z.1,z.2.val)).1) hfU hfI hmass
  have hslice : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    have heq : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = univ := by
      ext t
      simp only [PParabolic.FunctionSpaces.Internal.Evolution.timeSlice,PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val,PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,mem_ofPred_eq,mem_univ,iff_true]
      exact ⟨t.property.1,t.property.2.le⟩
    rw [heq,Measure.restrict_univ]
  rw [hslice] at hfinite
  let Uraw : PParabolic.Space n × ℝ → ℝ := PParabolic.Examples.Internal.Examples.BallBand.ballBandExtendTime U
  let Graw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Examples.Internal.Examples.BallBand.ballBandExtendTime G
  have hUcomp : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => Uraw (y.1,y.2.val)) = U := by
    funext y
    simp only [Uraw,PParabolic.Examples.Internal.Examples.BallBand.ballBandExtendTime,dif_pos y.2.property]
  have hGcomp : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => Graw (y.1,y.2.val)) = G := by
    funext y
    simp only [Graw,PParabolic.Examples.Internal.Examples.BallBand.ballBandExtendTime,dif_pos y.2.property]
  have hUrawMem : MemLp Uraw p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp (hUcomp ▸ hUp)
  have hGrawMem : MemLp Graw p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp (hGcomp ▸ hG)
  have hweak : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => Uraw (x,t.val)) (fun x i => Graw (x,t.val) i) := by
    filter_upwards [hrep.2.2,hW.2.2.1] with t ht hzt
    have hw := PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r)) (z t).toClass.property
    have hv : ((z t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t) :=
      ((z t).toValueLp_ae hp).symm.trans ((EventuallyEq.of_eq (congrArg (fun v : PParabolic.FunctionSpaces.ValueLp D => (v : PParabolic.Space n → ℝ)) hzt)).trans ht.1.symm)
    have hw' := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) hv (fun i => ht.2.symm.fun_comp (fun v : PParabolic.HilbertVec n => v i)))
    have hUt : (fun x => Uraw (x,t.val)) = fun x => U (x,t) := funext (fun x => congrFun hUcomp (x,t))
    have hGt : (fun x i => Graw (x,t.val) i) = fun x i => G (x,t) i := by
      funext x i
      exact congrArg (fun v : PParabolic.HilbertVec n => v i) (congrFun hGcomp (x,t))
    rw [hUt,hGt]
    exact hw' 
  have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Uraw Graw :=
    ⟨hUrawMem,hGrawMem,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp hweak⟩
  refine ⟨Uraw,Graw,hE,?_,?_⟩
  · filter_upwards [hrep.2.2] with t ht
    have hUt : (fun x => Uraw (x,t.val)) = fun x => U (x,t) := funext (fun x => congrFun hUcomp (x,t))
    rw [hUt]
    exact ht.1
  · have hGi : Integrable (fun y => ‖G y‖ ^ p.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      simpa only [PParabolic.Exponent.q_toReal] using hG.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    have hconvert : (∫ z in D ×ˢ Ioo b T, ‖Graw z‖ ^ p.val) =
        ∫ t, ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [Measure.volume_eq_prod,← Measure.prod_restrict]
      change (∫ z, ‖Graw z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = _
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T (fun z => ‖Graw z‖ ^ p.val)]
      calc
        _ = ∫ z, ‖G z‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
          integral_congr_ae (ae_of_all _ fun z => congrArg (fun v : PParabolic.HilbertVec n => ‖v‖ ^ p.val) (congrFun hGcomp z))
        _ = _ := integral_prod_symm _ hGi
    rw [hconvert]
    have hap : a * a ^ (p.val-1) = a ^ p.val := by
      conv_lhs => lhs; rw [← Real.rpow_one a]
      rw [← Real.rpow_add ha, show 1+(p.val-1)=p.val by ring]
    calc
      _ ≤ a*(M*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r))).toReal*(t₁-t₀)) := hfinite
      _ = _ := by dsimp [M]; rw [← mul_assoc a,← mul_assoc a,← mul_assoc a,← mul_assoc a,hap]

/-- Assuming the radial integrability, nonnegativity, monotonicity, and weak
solution properties `staged_radial_profile` and the zero-data solution family
`u` satisfying `hsol`, this constructs global local Sobolev and gradient data
on the half-infinite cylinder. Each finite-horizon path agrees with the global
value almost everywhere, and the global gradient has the stated energy bound.
The corresponding theorem in `BallBand.Final` supplies this profile using
`ball_band_radial_profile` from `BallBand.RadialWeak`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.ball_band_energy_bound
    (staged_radial_profile :
      ∀ {n : ℕ}, 2 ≤ n → (p : PParabolic.Exponent) → 1 < p.val → p.val < n →
      (r sigma g : ℝ) → 0 < r → 0 < sigma → sigma < 1 → 0 < g →
      (y : PParabolic.Space n) →
      (∀ x : PParabolic.Space n, IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r))
        (Set.Ioi (PParabolic.spatialLength (x-y)))) ∧
      (∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      (∀ x x', PParabolic.spatialLength (x-y) ≤ PParabolic.spatialLength (x'-y) →
        PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g))
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (L r s a : ℝ) (y : PParabolic.Space n) (t₀ t₁ : ℝ)
    (hL : 4 < L) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
    (ht : t₀ < t₁) (hJ : Icc t₀ t₁ ⊆ Ioo (-5*s) s)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ⊆ PParabolic.euclideanBall (n := n) (8*L*r))
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (u : ∀ (T : ℝ), -5*s < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L*r)) (-5*s) T)
    (hsol : ∀ (T : ℝ) (hT : -5*s < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r)) hp hT
        0 (fun x t _ => PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a
          (PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1)
          r sigma y (Icc t₀ t₁) (x,t.val)) (u T hT)) :
    ∃ U : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.euclideanBall (8*L*r) ×ˢ Ioi (-5*s)) U ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall (8*L*r) ×ˢ Ioi (-5*s)) U H ∧
      (∀ (T : ℝ) (hT : s < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5*s) T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))]
          (u T (by linarith)).interior t) ∧
      (∀ (T : ℝ) (_hT : s < T), PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (8*L*r)) (-5*s) T U H) ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.euclideanBall (8*L*r) ×ˢ Ioi (-5*s))) ∧
      (∫ z in PParabolic.euclideanBall (8*L*r) ×ˢ Ioi (-5*s), ‖H z‖ ^ p.val) ≤
        a^p.val * PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1 * r^(-p.val) *
          (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r))).toReal * (t₁-t₀) := by
  classical
  let D := PParabolic.euclideanBall (n := n) (8*L*r)
  let b := -5*s
  let g := PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1
  let C := a^p.val*g*r^(-p.val)*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r))).toReal*(t₁-t₀)
  have hbs : b < s := by dsimp [b]; linarith
  let P : ∀ T : ℝ, s < T → PParabolic.FunctionSpaces.Evolution.HPath D b T := fun T hT => u T (hbs.trans hT)
  have hfinite (T : ℝ) (hT : s < T) := Wiener.Examples.BallBand.ball_band_finite_energy staged_radial_profile hn p hpc
    hpUpper hneq2 sigma hsigma hsigma1 L r s a y t₀ t₁ hL hr hs ha ht hJ hball hp T hT
    (P T hT) (hsol T (hbs.trans hT))
  choose V G hE hsections henergyBound using hfinite
  have hg : 0 < g := (PParabolic.Examples.Internal.Examples.g_ball_band_mass_constant p.val sigma hn p.one_lt hpUpper hsigma hsigma1).1
  have hballSource : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) ≤ sigma*r} ⊆
      PParabolic.euclideanBall (n := n) (8*L*r) := by
    rw [← PParabolic.Examples.closure_euclideanBallAt_eq y (mul_pos hsigma hr)]
    exact hball
  obtain ⟨u0,_react,_sol0,_data,huniq,hcompat,_ball,_interval,_hfdata,_outer,_global⟩ :=
    PParabolic.Examples.Internal.Examples.BallBand.exists_ball_band_source_solution hn p hp hpUpper hneq2 L r s sigma a g y t₀ t₁
      hL hr hs hsigma hsigma1 ha hg ht hJ hballSource
  have hsame (T : ℝ) (hT : b < T) : u T hT = u0 T hT := huniq T hT (u T hT) (hsol T hT)
  have hcoherent : ∀ T₁ h₁ T₂ h₂ (t : ℝ) (htb : b ≤ t) (ht₁ : t ≤ T₁) (ht₂ : t ≤ T₂),
      P T₁ h₁ ⟨t,htb,ht₁⟩ = P T₂ h₂ ⟨t,htb,ht₂⟩ := by
    intro T₁ h₁ T₂ h₂ t htb ht₁ ht₂
    change u T₁ (hbs.trans h₁) _ = u T₂ (hbs.trans h₂) _
    rw [hsame,hsame]
    rcases le_total T₁ T₂ with hle | hle
    · exact hcompat T₁ _ T₂ _ hle ⟨t,htb,ht₁⟩
    · exact (hcompat T₂ _ T₁ _ hle ⟨t,htb,ht₂⟩).symm
  have hVm (T : ℝ) (hT : s < T) : AEStronglyMeasurable (V T hT)
      (volume.restrict (PParabolic.spaceTimeCylinder D b T)) := by
    have h := (hE T hT).value_memLp.aestronglyMeasurable
    rwa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] at h
  obtain ⟨U,hUm,hUeq⟩ := PParabolic.Capacity.Internal.Necessity.compatible_energy_paths_measurable_glue D
    (PParabolic.Analysis.isOpen_euclideanBall (8*L*r)) b s P hcoherent V hVm hsections
  obtain ⟨hlocal,H,hH⟩ := PParabolic.Capacity.Internal.Necessity.finite_energy_representative_local p D
    (PParabolic.Analysis.isOpen_euclideanBall (8*L*r)) b s U V hUm hUeq (fun T hT => ⟨G T hT,hE T hT⟩)
  have hgradient := (PParabolic.Capacity.Internal.Necessity.coherent_gradient_pairing_on_horizons p D
    (PParabolic.Analysis.isOpen_euclideanBall (8*L*r)) b s U H V G hlocal hH hUeq hE).1
  have hUsections := PParabolic.Capacity.Internal.Necessity.compatible_energy_paths_sections D b s P V U
    (fun T _hT => hUm.mono_measure (Measure.restrict_mono (by intro z hz; exact ⟨hz.1,hz.2.1⟩) le_rfl))
    hVm hUeq hsections
  have hglobal := Wiener.Examples.BallBand.coherent_energy_integral_bound_probe p (8*L*r) b s C hbs H hH.1
    (fun T hT => ⟨V T hT,G T hT,hE T hT,hgradient T hT,henergyBound T hT⟩)
  refine ⟨U,H,hlocal,hH,hUsections,?_,hglobal.1,hglobal.2⟩
  intro T hT
  apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hE T hT)))
  · have heq := (hUeq T hT).symm
    rwa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  · have heq := (hgradient T hT).symm
    rwa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]

end Wiener.Examples.BallBand
