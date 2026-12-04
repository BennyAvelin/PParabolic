/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.API.DirichletValueEmbedding
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Existence.HomogeneousReplacement.Terminal.ReflectedComparison
public import PParabolic.Equation.Weak.Testing.CappedComparison
import PParabolic.Equation.Weak.Testing.GradientProductDuality
import PParabolic.FunctionSpaces.TimeDependent.TimeReflection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Terminal cap energy identifies the reflected solution order. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Existence.Internal.Replacement

private theorem backward_energy_order_terminal_cap_integral_sq
    {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    (∫ x, (f x) ^ 2 ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x, inner ℝ (f x) (f x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [real_inner_self_eq_norm_sq]
      simp [Real.norm_eq_abs]
    _ = inner ℝ f f := (L2.inner_def f f).symm
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

private theorem backward_energy_order_terminal_cap_integral_sq_sub
    {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n)
    (f g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    (∫ x, ((f : PParabolic.Space n → ℝ) x - g x) ^ 2
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) = ‖f - g‖ ^ 2 := by
  have hEq : (fun x => (f : PParabolic.Space n → ℝ) x - g x) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      fun x => ((f - g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
        PParabolic.Space n → ℝ) x := by
    filter_upwards [Lp.coeFn_sub f g] with x hx
    have hx' := hx.symm
    simp only [Pi.sub_apply] at hx' ⊢
    exact hx'
  calc
    _ = ∫ x, ((f - g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
        PParabolic.Space n → ℝ) x ^ 2
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
      apply integral_congr_ae
      filter_upwards [hEq] with x hx
      rw [hx]
    _ = ‖f - g‖ ^ 2 :=
      backward_energy_order_terminal_cap_integral_sq D (f - g)

private theorem backward_energy_order_terminal_cap_integrable_sq
    {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    Integrable (fun x => (f x) ^ 2)
      (PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
  have hEq : (fun x => (f x) ^ 2) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      fun x => inner ℝ (f x) (f x) := by
    filter_upwards [] with x
    rw [real_inner_self_eq_norm_sq]
    simp [Real.norm_eq_abs]
  exact (integrable_congr hEq).2 (L2.integrable_inner f f)

private theorem backward_energy_order_terminal_cap_integrable_sq_sub
    {n : ℕ} (D : PParabolic.GeneralReference.ReferenceDomain n)
    (f g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
    Integrable (fun x => ((f : PParabolic.Space n → ℝ) x - g x) ^ 2)
      (PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
  have hEq : (fun x => (f : PParabolic.Space n → ℝ) x - g x) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      fun x => ((f - g : PParabolic.FunctionSpaces.ValueLp D.carrier) :
        PParabolic.Space n → ℝ) x := by
    filter_upwards [Lp.coeFn_sub f g] with x hx
    have hx' := hx.symm
    simp only [Pi.sub_apply] at hx' ⊢
    exact hx'
  exact (integrable_congr (by
    filter_upwards [hEq] with x hx
    rw [hx])).2 (backward_energy_order_terminal_cap_integrable_sq D (f - g))

private theorem backward_energy_order_terminal_cap_cap_le_two_squares
    {a c : ℝ} :
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (a - c)
      ≤ a ^ 2 + c ^ 2 := by
  have hc := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_quadratic
    (show 0 ≤ (1 : ℝ) by norm_num) (a - c)
  have hmax : max (a - c) 0 ≤ |a| + |c| := by
    apply max_le
    · linarith [le_abs_self a, neg_le_abs c]
    · positivity
  have hsq : (max (a - c) 0) ^ 2 ≤ (|a| + |c|) ^ 2 :=
    (sq_le_sq₀ (le_max_right _ _) (by positivity)).2 hmax
  have hsum : (|a| + |c|) ^ 2 ≤ 2 * (a ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (|a| - |c|), sq_abs a, sq_abs c]
  nlinarith

private theorem backward_energy_order_bottom_cap_average
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ : ℝ} (hbt : b < τ)
    (U : PParabolic.Space n × ℝ → ℝ)
    (HU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hUenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier b τ U HU)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgu : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x, τ))
    (hMS : Tendsto (fun δ : ℝ => δ⁻¹ *
      ∫ t in Ioo (τ - δ) τ,
        (∫ x, (U (x,t) - U (x,τ)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (hVτ : V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = g)
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (z : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
    (Gv : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n)
    (hjoint : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p D.geometry.1 D.geometry.2.2.1 V z v Gv)
    (hdist : PParabolic.Equation.LocalEnergy.Weak.SignedCapDistribution D.carrier b τ 1
      (reflectedValueDifference b τ hbt U v)
      (reflectedGradientDifference b τ hbt HU Gv)
      (reflectedFluxDifference p b τ hbt HU Gv)
      (fun _ => 0)) :
    PParabolic.Equation.LocalEnergy.Weak.BottomCapAverage D.carrier b τ 1
      (reflectedValueDifference b τ hbt U v) := by
  classical
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μT := volume.restrict (Ioo b τ)
  let μP := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ
  let Q : PParabolic.Space n × ℝ → ℝ :=
    reflectedValueDifference b τ hbt U v
  let cap : PParabolic.Space n × ℝ → ℝ := fun y =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (Q y)
  let E : ℝ → ℝ := fun t => ∫ x, cap (x,t) ∂μD
  let F : ℝ → ℝ := fun t => ∫ x, (U (x,t) - g x) ^ 2 ∂μD
  letI c10gBackwardEnergyOrderTerminalCapFiniteSpatial :
      IsFiniteMeasure (volume.restrict D.carrier) :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  letI c10gBackwardEnergyOrderTerminalCapFiniteTime :
      IsFiniteMeasure (volume.restrict (Ioo b τ)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  letI c10gBackwardEnergyOrderTerminalCapFiniteCylinder : IsFiniteMeasure μP := by
    dsimp [μP, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  have h2p : (2 : ℝ≥0∞) ≤ p.q := by
    rw [PParabolic.Exponent.q]
    calc
      (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
      _ ≤ ENNReal.ofReal p.val := ENNReal.ofReal_le_ofReal hp2.le
  have hU2 : MemLp U 2 μP := hUenergy.value_memLp.mono_exponent h2p
  have hg2 : MemLp (fun y : PParabolic.Space n × ℝ => g y.1) 2 μP := by
    exact (Lp.memLp g).comp_fst (volume.restrict (Ioo b τ))
  have hdiff2 : MemLp (fun y : PParabolic.Space n × ℝ => U y - g y.1) 2 μP :=
    hU2.sub hg2
  have hdiffSq : Integrable (fun y : PParabolic.Space n × ℝ =>
      (U y - g y.1) ^ 2) μP := by
    have h := hdiff2.integrable_norm_rpow (by norm_num) (by norm_num)
    have hpow : Integrable (fun y : PParabolic.Space n × ℝ =>
        |U y - g y.1| ^ (2 : ℝ)) μP := by
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs] using h
    have heq : (fun y : PParabolic.Space n × ℝ =>
        |U y - g y.1| ^ (2 : ℝ)) = fun y => (U y - g y.1) ^ 2 := by
      funext y
      change |U y - g y.1| ^ ((2 : ℕ) : ℝ) = _
      rw [Real.rpow_natCast, sq_abs]
    exact hpow.congr (Eventually.of_forall (fun y => congrFun heq y))
  have hFint : Integrable F μT := by
    change Integrable (fun t => ∫ x, (U (x,t) - g x) ^ 2 ∂μD) μT
    exact hdiffSq.integral_prod_right
  have hFsec : ∀ᵐ t ∂μT,
      Integrable (fun x => (U (x,t) - g x) ^ 2) μD := by
    exact hdiffSq.prod_left_ae
  have hFraw (t : ℝ) : F t =
      ∫ x, (U (x,t) - U (x,τ)) ^ 2 ∂μD := by
    apply integral_congr_ae
    filter_upwards [hgu] with x hx
    rw [← hx]
  have hMSg : Tendsto (fun δ : ℝ => δ⁻¹ *
      ∫ t in Ioo (τ - δ) τ, F t ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply hMS.congr'
    filter_upwards [] with δ
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    exact (hFraw t).symm
  have hdistCap : Integrable cap μP := by
    exact hdist.1
  have hEint : Integrable E μT := by
    change Integrable (fun t => ∫ x, cap (x,t) ∂μD) μT
    exact hdistCap.integral_prod_right
  have hcapSlices : ∀ᵐ t ∂μT, Integrable (fun x => cap (x,t)) μD :=
    hdistCap.prod_left_ae
  have hVreal : ∀ᵐ t ∂volume.restrict (Ioo b τ),
      ∀ ht : t ∈ Ioo b τ,
        (fun x => v (x, ⟨t, ht⟩)) =ᵐ[μD]
          (V (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht.1, ht.2⟩) :
            PParabolic.Space n → ℝ) := by
    let P : ℝ → Prop := fun t => ∀ ht : t ∈ Ioo b τ,
      (fun x => v (x, ⟨t, ht⟩)) =ᵐ[μD]
        (V (PParabolic.FunctionSpaces.Evolution.Time.toClosed ⟨t, ht.1, ht.2⟩) :
          PParabolic.Space n → ℝ)
    have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ, P t.val := by
      filter_upwards [hjoint.2.2] with t ht
      intro ht'
      have hteq : (⟨t.val, ht'.1, ht'.2⟩ :
          PParabolic.FunctionSpaces.Evolution.Time b τ) = t := Subtype.ext rfl
      simpa only [P, hteq, PParabolic.FunctionSpaces.Evolution.HPath.interior] using ht.1
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp htime
  let r : ℝ → ℝ := fun t => b + τ - t
  have hreflect : ∀ t ∈ Ioo b τ, r t ∈ Ioo b τ := by
    intro t ht
    dsimp [r]
    constructor <;> linarith [ht.1, ht.2]
  have hFglobal : ∀ᵐ t ∂volume,
      t ∈ Ioo b τ → Integrable (fun x => (U (x,t) - g x) ^ 2) μD :=
    (ae_restrict_iff' measurableSet_Ioo).mp hFsec
  have hFglobalR :=
    (volume.measurePreserving_sub_left (b + τ)).quasiMeasurePreserving.ae hFglobal
  have hVglobal : ∀ᵐ t ∂volume,
      t ∈ Ioo b τ →
        ∀ ht : t ∈ Ioo b τ,
          (fun x => v (x, ⟨t, ht⟩)) =ᵐ[μD]
            (V (PParabolic.FunctionSpaces.Evolution.Time.toClosed
              ⟨t, ht.1, ht.2⟩) : PParabolic.Space n → ℝ) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hVreal
  have hVglobalR :=
    (volume.measurePreserving_sub_left (b + τ)).quasiMeasurePreserving.ae hVglobal
  have hFext : Integrable ((Ioo b τ).indicator F) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 hFint
  have hFextR : Integrable (fun s => ((Ioo b τ).indicator F) (r s)) volume := by
    exact (volume.measurePreserving_sub_left (b + τ)).integrable_comp_of_integrable hFext
  dsimp only [PParabolic.Equation.LocalEnergy.Weak.BottomCapAverage]
  change Tendsto (fun δ : ℝ => δ⁻¹ *
    (∫ t in Ioo b (b + δ), E t ∂volume.restrict (Ioo b τ)))
    (𝓝[>] (0 : ℝ)) (𝓝 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := ε / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hVcontAt := V.continuous.continuousAt
    (x := PParabolic.FunctionSpaces.Evolution.terminalTime hbt)
  obtain ⟨d, hdpos, hclose⟩ := Metric.continuousAt_iff.mp hVcontAt
    (Real.sqrt η) (Real.sqrt_pos.mpr hη)
  have hsourceEvent : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      δ⁻¹ * (∫ t in Ioo (τ - δ) τ, F t ∂volume) < η :=
    hMSg.eventually (Iio_mem_nhds hη)
  have hδsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      δ < min d (τ - b) :=
    (eventually_lt_nhds (lt_min hdpos (sub_pos.mpr hbt))).filter_mono
      nhdsWithin_le_nhds
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [hsourceEvent, hδsmall, hδpos] with δ hsource hsmall hδ
  have hδd : δ < d := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hδτ : δ < τ - b := lt_of_lt_of_le hsmall (min_le_right _ _)
  let Jδ : Set ℝ := Ioo b (b + δ)
  let Kδ : Set ℝ := Ioo (τ - δ) τ
  have hJsubset : Jδ ⊆ Ioo b τ := by
    intro s hs
    exact ⟨hs.1, by dsimp [Jδ] at hs; linarith [hs.2, hδτ]⟩
  have hKsubset : Kδ ⊆ Ioo b τ := by
    intro t ht
    exact ⟨by dsimp [Kδ] at ht; linarith [ht.1, hδτ], ht.2⟩
  have htimeFromJ (s : ℝ) (hs : s ∈ Jδ) : r s ∈ Kδ := by
    constructor
    · dsimp [r, Kδ, Jδ] at *
      linarith [hs.1, hs.2]
    · dsimp [r]
      linarith [hs.1]
  have hcapJ : Integrable E (volume.restrict Jδ) :=
    hEint.mono_measure (Measure.restrict_mono_set volume hJsubset)
  have hFrefJ : Integrable (fun s => F (r s)) (volume.restrict Jδ) := by
    have hcomp := hFextR.mono_measure
      (Measure.restrict_le_self : volume.restrict Jδ ≤ volume)
    have heq : (fun s => ((Ioo b τ).indicator F) (r s)) =ᵐ[
        volume.restrict Jδ] fun s => F (r s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simp [Set.indicator_of_mem (hKsubset (htimeFromJ s hs))]
    exact hcomp.congr heq
  have hRhsJ : Integrable (fun s => F (r s) + η) (volume.restrict Jδ) :=
    hFrefJ.add (integrable_const η)
  have hFglobalRJ := hFglobalR.filter_mono
    (ae_mono (Measure.restrict_le_self : volume.restrict Jδ ≤ volume))
  have hVglobalRJ := hVglobalR.filter_mono
    (ae_mono (Measure.restrict_le_self : volume.restrict Jδ ≤ volume))
  have hcapBound : ∀ᵐ s ∂volume.restrict Jδ, E s ≤ F (r s) + η := by
    have hcapSlicesJ := hcapSlices.filter_mono
      (ae_mono (Measure.restrict_mono_set volume hJsubset))
    filter_upwards [hcapSlicesJ, hFglobalRJ, hVglobalRJ,
      ae_restrict_mem measurableSet_Ioo] with s hcapIt hFs hVs hs
    have htK : r s ∈ Kδ := htimeFromJ s (by simpa [Jδ] using hs)
    have ht : r s ∈ Ioo b τ := hKsubset htK
    have hFIt : Integrable (fun x => (U (x, r s) - g x) ^ 2) μD := hFs ht
    have hvsec := hVs ht ht
    let tsub : PParabolic.FunctionSpaces.Evolution.Time b τ := ⟨r s, ht⟩
    let tc : PParabolic.FunctionSpaces.Evolution.ClosedTime b τ :=
      PParabolic.FunctionSpaces.Evolution.Time.toClosed tsub
    have hdistV : dist tc (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) < d := by
      have hdistEq : dist tc
          (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = τ - r s := by
        calc
          dist tc (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) =
              dist (r s) τ := rfl
          _ = |r s - τ| := Real.dist_eq _ _
          _ = τ - r s := by
            rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
            ring
      rw [hdistEq]
      dsimp [Jδ] at hs
      have htimeGap : τ - r s = s - b := by dsimp [r]; ring
      rw [htimeGap]
      linarith [hs.2, hδd]
    have hclose' := hclose hdistV
    rw [hVτ, dist_eq_norm] at hclose'
    have hVsmall : ‖V tc - g‖ ^ 2 < η := by
      have hnorm : ‖V tc - g‖ < Real.sqrt η := by
        simpa only [dist_eq_norm] using hclose'
      nlinarith [Real.sq_sqrt hη.le, norm_nonneg (V tc - g), Real.sqrt_nonneg η]
    have hvspace : (fun x => v (x, tsub) - g x) =ᵐ[μD]
        fun x => (V tc) x - g x := by
      filter_upwards [hvsec] with x hvx
      rw [hvx]
    have hvSqInt : Integrable (fun x => (v (x, tsub) - g x) ^ 2) μD := by
      exact (integrable_congr (by
        filter_upwards [hvspace] with x hx
        rw [hx])).2 (backward_energy_order_terminal_cap_integrable_sq_sub D (V tc) g)
    have hpoint : ∀ᵐ x ∂μD, cap (x,s) ≤
        (U (x, r s) - g x) ^ 2 + (v (x, tsub) - g x) ^ 2 := by
      filter_upwards [] with x
      have hQ : Q (x,s) = U (x, r s) - v (x,tsub) := by
        dsimp [Q, reflectedValueDifference, r]
        have hts : b + τ - s ∈ Ioo b τ := by
          dsimp [r] at ht
          exact ht
        have htimeInv : PParabolic.Equation.Internal.timeSubtypeRepresentative hbt (b + τ - s) = tsub := by
          apply Subtype.ext
          simp [PParabolic.Equation.Internal.timeSubtypeRepresentative, hts, tsub, r]
        rw [htimeInv]
      rw [show cap (x,s) =
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy 1 (Q (x,s)) by
            rfl, hQ]
      have h := backward_energy_order_terminal_cap_cap_le_two_squares
        (a := U (x, r s) - g x) (c := v (x, tsub) - g x)
      convert h using 1; ring_nf
    have hmono := integral_mono_ae hcapIt (hFIt.add hvSqInt) hpoint
    have hFident : (∫ x, (U (x,r s) - g x) ^ 2 ∂μD) = F (r s) := rfl
    have hvIdent : (∫ x, (v (x,tsub) - g x) ^ 2 ∂μD) = ‖V tc - g‖ ^ 2 := by
      calc
        _ = ∫ x, (((V tc : PParabolic.Space n → ℝ) x) - g x) ^ 2 ∂μD := by
          exact integral_congr_ae (by
            filter_upwards [hvspace] with x hx
            rw [hx]
          )
        _ = ‖V tc - g‖ ^ 2 := by
          simpa only [μD] using
            backward_energy_order_terminal_cap_integral_sq_sub D (V tc) g
    dsimp [E, cap] at hmono
    rw [integral_add hFIt hvSqInt, hFident, hvIdent] at hmono
    linarith
  have hmeasureJ : (volume.restrict Jδ Set.univ).toReal = δ := by
    simp [Jδ, hδ.le]
  have hFSet : (∫ s in Jδ, F (r s) ∂volume) =
      ∫ t in Kδ, F t ∂volume := by
    calc
      (∫ s in Jδ, F (r s) ∂volume) =
          ∫ s in b..b + δ, F ((b + τ) - s) := by
        dsimp [Jδ, r]
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (a := b) (b := b + δ)
            (le_add_of_nonneg_right hδ.le)]
      _ = ∫ t in τ - δ..τ, F t := by
        rw [intervalIntegral.integral_comp_sub_left]
        congr 1 <;> ring
      _ = ∫ t in Kδ, F t ∂volume := by
        dsimp [Kδ]
        rw [intervalIntegral.integral_of_le (a := τ - δ) (b := τ)
          (sub_le_self _ hδ.le), integral_Ioc_eq_integral_Ioo]
  have hsum : (∫ s, E s ∂volume.restrict Jδ) ≤
      ∫ s, (F (r s) + η) ∂volume.restrict Jδ := integral_mono_ae hcapJ hRhsJ hcapBound
  have hsum' : (∫ s, (F (r s) + η) ∂volume.restrict Jδ) =
      (∫ t in Kδ, F t ∂volume) + η * δ := by
    rw [integral_add hFrefJ (integrable_const η), integral_const,
      measureReal_def, hmeasureJ, smul_eq_mul]
    rw [hFSet]
    ring
  have hcapavg : δ⁻¹ * (∫ s in Jδ, E s ∂volume) ≤
      δ⁻¹ * (∫ t in Kδ, F t ∂volume) + η := by
    have hmul := mul_le_mul_of_nonneg_left (hsum.trans_eq hsum')
      (inv_nonneg.mpr hδ.le)
    have hηscale : δ⁻¹ * (η * δ) = η := by
      field_simp [ne_of_gt hδ]
    calc
      _ ≤ δ⁻¹ * (∫ t in Kδ, F t ∂volume) + δ⁻¹ * (η * δ) := by
        simpa [mul_add] using hmul
      _ = _ := by rw [hηscale]
  have hcapnonneg : 0 ≤ δ⁻¹ * (∫ s in Jδ, E s ∂volume) := by
    apply mul_nonneg (inv_nonneg.mpr hδ.le)
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp [E]
    exact integral_nonneg fun x =>
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg
        (by norm_num) _
  have hsmallavg : δ⁻¹ * (∫ t in Kδ, F t ∂volume) + η < ε := by
    dsimp [Kδ] at hsource ⊢
    dsimp [η] at hsource ⊢
    linarith
  have hlt : δ⁻¹ * (∫ s in Jδ, E s ∂volume) < ε :=
    hcapavg.trans_lt hsmallavg
  have hcapSet : (∫ t in Jδ, E t ∂volume.restrict (Ioo b τ)) =
      ∫ t, E t ∂volume.restrict Jδ := by
    have hrestrict : (volume.restrict (Ioo b τ)).restrict Jδ =
        volume.restrict Jδ := by
      rw [Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr hJsubset]
    change ∫ t, E t ∂(volume.restrict (Ioo b τ)).restrict Jδ = _
    rw [hrestrict]
  rw [Real.dist_eq, sub_zero, hcapSet, abs_of_nonneg hcapnonneg]
  exact hlt

/-- The actual selected terminal trace and its left mean-square limit force the reflected cap energy
to vanish at the bottom; the cap-zero theorem then gives the joint source order after reflecting
back. -/
theorem backward_energy_order_terminal_cap {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b τ : ℝ} (hbt : b < τ)
    (U : PParabolic.Space n × ℝ → ℝ)
    (HU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hUenergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
      D.carrier b τ U HU)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hgu : (g : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => U (x, τ))
    (hMS : Tendsto (fun δ : ℝ => δ⁻¹ *
      ∫ t in Ioo (τ - δ) τ,
        (∫ x, (U (x,t) - U (x,τ)) ^ 2
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (V : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (hVτ : V (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = g)
    (v : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (z : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
    (Gv : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n)
    (hjoint : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
      hn p D.geometry.1 D.geometry.2.2.1 V z v Gv)
    (hdist : PParabolic.Equation.LocalEnergy.Weak.SignedCapDistribution D.carrier b τ 1
      (reflectedValueDifference b τ hbt U v)
      (reflectedGradientDifference b τ hbt HU Gv)
      (reflectedFluxDifference p b τ hbt HU Gv)
      (fun _ => 0))
    (hflux : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        D.carrier b τ,
      0 ≤ inner ℝ
        (reflectedFluxDifference p b τ hbt HU Gv y)
        (if 0 < reflectedValueDifference b τ hbt U v y ∧
            reflectedValueDifference b τ hbt U v y < 1 then
          reflectedGradientDifference b τ hbt HU Gv y else 0)) :
    PParabolic.Equation.LocalEnergy.Weak.BottomCapAverage D.carrier b τ 1
        (reflectedValueDifference b τ hbt U v) ∧
      (∀ᵐ q ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ,
        U (q.1, q.2.val) ≤ v q) := by
  have hbottom := backward_energy_order_bottom_cap_average hn p hp2 D hbt
    U HU hUenergy g hgu hMS V hVτ v z Gv hjoint hdist
  have hcompare := PParabolic.Equation.LocalEnergy.Weak.ae_nonpos_of_signedCapDistribution D.carrier hbt
    (by norm_num : (0 : ℝ) < 1)
    (reflectedValueDifference b τ hbt U v)
    (reflectedGradientDifference b τ hbt HU Gv)
    (reflectedFluxDifference p b τ hbt HU Gv)
    (fun _ => 0) hdist hbottom
    (Filter.Eventually.of_forall (fun _ => le_rfl)) hflux
  have hcompareAmbient : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b τ),
      reflectedValueDifference b τ hbt U v y ≤ 0 := by
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        D.carrier b τ = volume.restrict (D.carrier ×ˢ Ioo b τ) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [← hmeasure]
    exact hcompare
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let ρ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ :=
    fun q => (q.1, PParabolic.FunctionSpaces.Evolution.timeReflectionOpen b τ hbt q.2)
  have htoSubtype : ∀ᵐ q ∂μQ,
      reflectedValueDifference b τ hbt U v
        (PParabolic.Equation.Internal.cylinderProductToSpaceTime q) ≤ 0 := by
    exact (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ).quasiMeasurePreserving.ae
      hcompareAmbient
  have hρ : MeasurePreserving ρ μQ μQ := by
    change MeasurePreserving ρ
      ((PParabolic.FunctionSpaces.spatialMeasure D.carrier).prod
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)) _
    exact MeasurePreserving.prod (MeasurePreserving.id _)
      (PParabolic.FunctionSpaces.Evolution.measurePreserving_timeReflectionOpen b τ hbt)
  have htoSubtypeReflected : ∀ᵐ q ∂μQ,
      reflectedValueDifference b τ hbt U v
        (PParabolic.Equation.Internal.cylinderProductToSpaceTime (ρ q)) ≤ 0 := hρ.quasiMeasurePreserving.ae htoSubtype
  have horder : ∀ᵐ q ∂μQ, U (q.1, q.2.val) ≤ v q := by
    filter_upwards [htoSubtypeReflected] with q hq
    have hqeq : reflectedValueDifference b τ hbt U v
        (PParabolic.Equation.Internal.cylinderProductToSpaceTime (ρ q)) = U (q.1, q.2.val) - v q := by
      simp [reflectedValueDifference, PParabolic.Equation.Internal.cylinderProductToSpaceTime, ρ,
        PParabolic.FunctionSpaces.Evolution.timeReflectionOpen_apply, PParabolic.Equation.Internal.timeSubtypeRepresentative, q.2.property]
    rw [hqeq] at hq
    exact sub_nonpos.mp hq
  exact ⟨hbottom, horder⟩

end PParabolic.Existence.Internal.Replacement

end
