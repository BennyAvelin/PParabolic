/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.GelfandTriple.GelfandPrimitive
public import PParabolic.FunctionSpaces.TimeDependent.RealTimeReflection
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Reflection across both endpoints of the source time interval.
produce the reflected profiles and continuous V* path internally. There is no
H trace premise, H energy conclusion, or extension identity outside the enlarged
open time interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The original source profiles produce reflection on `(2b-T,2T-b)`. The raw
profiles are the literal three copies in `TimeReflection`; the continuous path
has the actual V* trace values at both joins. Only AE agreement is asserted
between that path and the canonical image of the raw reflection. All Lp,
L-infinity and weak derivative properties are conclusions. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.exists_gelfand_reflection
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hH : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    ∃ (U : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)))
      (W : C(PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b), StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))),
      ((fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
          (fun t => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        U t - U s = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      MemLp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      MemLp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z t)) ∞
        (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      Integrable (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z) (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      Integrable (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) (PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) ∧
      ((∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
        3 * ∫ t, ‖z t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ((∫ t, ‖PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d t‖ ^ p.dual.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
        3 * ∫ t, ‖d t‖ ^ p.dual.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ M : ℝ, (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)‖ ≤ M) →
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b),
          ‖PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z t)‖ ≤ M) ∧
      ((fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z t)))
          =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)] (fun t => W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
      (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b), s.val ≤ t.val →
        W t - W s = ∫ τ, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) (ht : t.val ≤ b),
        W t = U ⟨2*b-t.val, by constructor <;> linarith only [ht, t.property.1]⟩) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) (ht : t.val ∈ Icc b T),
        W t = U ⟨t.val, ht⟩) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) (ht : T ≤ t.val),
        W t = U ⟨2*T-t.val, by constructor <;> linarith only [ht, t.property.2]⟩) ∧
      (∀ (hext : 2*b-T < 2*T-b) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)),
        W t = U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) t -
          PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d)
            ⟨T, by constructor <;> linarith only [hbt]⟩) ∧
      (∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo (2*b-T) (2*T-b) →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b),
          inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z t))
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b), PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d t v * φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b))) := by
  obtain ⟨U, hU, hinc⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_continuous_gelfand_primitive hp hbt hz hd hweak
  have hdi := hd.integrable p.dual.q_one_lt.le
  let A : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) := (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := ho) (hb := hb) hp).comp
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp)
  let W : C(PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b), StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)) :=
    ⟨PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path hbt U d, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.continuous_path hbt U hdi⟩
  have hmap (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) :
      A (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z t) = PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile (fun τ => A (z τ)) t :=
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.map_profile A z t
  have hAE : (fun t => A (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b)]
      (fun t => W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) := by
    have ha := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile_ae_path hbt U hdi hU hinc
    filter_upwards [ha] with t ht
    rw [hmap]
    exact ht
  have hHmap (t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b)) :
      PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile z t) =
        PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.profile (fun τ => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z τ)) t :=
    PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.map_profile (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp) z t
  obtain ⟨hl, hm, hr⟩ := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_values hbt U hdi hinc
  refine ⟨U, W, hU, hinc, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_profile hz, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_derivative hd,
    ?_, (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_profile hz).integrable p.q_one_lt.le,
    (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_derivative hd).integrable p.dual.q_one_lt.le,
    ?_, ?_, ?_, hAE, PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_sub hbt U hdi, hl, hm, hr, ?_, ?_⟩
  · exact (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.memLp_profile hH).ae_eq (Eventually.of_forall fun t => (hHmap t).symm)
  · simpa only [PParabolic.Exponent.q_toReal] using
      PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.integral_norm_rpow_profile hbt hz p.q_ne_zero p.q_lt_top.ne
  · simpa only [PParabolic.Exponent.q_toReal] using
      PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.integral_norm_rpow_derivative hbt hd p.dual.q_ne_zero p.dual.q_lt_top.ne
  · intro M hM
    filter_upwards [PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.ae_norm_profile_le hM] with t ht
    rw [hHmap]
    exact ht
  · intro hext t
    let tT : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b) := ⟨T, by constructor <;> linarith only [hbt]⟩
    have hWP (s : PParabolic.FunctionSpaces.Evolution.ClosedTime (2*b-T) (2*T-b)) :
        W s = W (PParabolic.FunctionSpaces.Evolution.initialTime hext) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) s := by
      have hh := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_sub hbt U hdi (PParabolic.FunctionSpaces.Evolution.initialTime hext) s s.property.1
      change W s - W (PParabolic.FunctionSpaces.Evolution.initialTime hext) = PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) s at hh
      exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
    have hWT : W tT = U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) := hm tT ⟨hbt.le, le_rfl⟩
    have hPT := hWP tT
    rw [hWT] at hPT
    rw [hWP t, hPT]
    change W (PParabolic.FunctionSpaces.Evolution.initialTime hext) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) t =
      W (PParabolic.FunctionSpaces.Evolution.initialTime hext) + PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) tT +
        PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) t -
          PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hext (PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.derivative d) tT
    abel
  · intro v φ hφ hc hs
    let L := NormedSpace.inclusionInDoubleDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) v
    have hh := PParabolic.FunctionSpaces.Internal.Evolution.TimeReflection.path_test_identity hbt U hdi L hφ hc hs
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time (2*b-T) (2*T-b), L (W (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (2*b-T) (2*T-b) := by
        apply integral_congr_ae
        filter_upwards [hAE] with t ht
        exact congrArg (fun x => L x * deriv φ t.val) ht
      _ = _ := hh

end Wiener.Evolution
end
