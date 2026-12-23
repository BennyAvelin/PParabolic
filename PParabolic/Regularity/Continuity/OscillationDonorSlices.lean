/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Regularity.Continuity.ReciprocalSquareEstimate
import PParabolic.Regularity.Continuity.TranslatedEnergyTrace
import PParabolic.Regularity.Continuity.IntrinsicOscillationNormalization
import PParabolic.Equation.Weak.CarrierAdapters
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Bounds.Defs
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic
import PParabolic.Regularity.Singular.Lower.PastRepresentative
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity


/-! Good Lebesgue slices and a fixed sign for the selected initial slices. -/

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Regularity

private theorem dr9_measure_real_half_of_ae_union {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (A B : Set α)
    (hcover : ∀ᵐ x ∂μ, x ∈ A ∨ x ∈ B) :
    μ.real A ≥ μ.real univ / 2 ∨ μ.real B ≥ μ.real univ / 2 := by
  have hUnionAE : Set.union A B =ᵐ[μ] univ := by
    filter_upwards [hcover] with x hx
    apply propext
    change (x ∈ A ∨ x ∈ B) ↔ True
    simpa using hx
  have hUnionMeasure : μ (Set.union A B) = μ univ := measure_congr hUnionAE
  have hUnion : μ.real (Set.union A B) = μ.real univ :=
    congrArg ENNReal.toReal hUnionMeasure
  have hle := measureReal_union_le (μ := μ) A B
  by_contra hn
  push Not at hn
  have hltA : μ.real A < μ.real univ / 2 := hn.1
  have hltB : μ.real B < μ.real univ / 2 := hn.2
  have hsum : μ.real univ ≤ μ.real A + μ.real B := by
    rw [← hUnion]
    exact hle
  linarith

private theorem dr9_exists_strictMono_tendsto_of_ae
    {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop (𝓝 b) ∧
      ∀ j, s j ∈ Ioo a b ∧ P (s j) := by
  let S : Set ℝ := {t | t ∈ Ioo a b ∧ P t}
  have hcofinal : ∀ c : ℝ, c < b → ∃ t ∈ S, c < t := by
    intro c hcb
    let J : Set ℝ := Ioo (max a c) b
    have hleft : max a c < b := max_lt hab hcb
    have hJ : J ⊆ Ioo a b := by
      intro t ht
      exact ⟨lt_of_le_of_lt (le_max_left a c) ht.1, ht.2⟩
    have hPj : ∀ᵐ t ∂volume.restrict J, P t :=
      hP.filter_mono (ae_mono (Measure.restrict_mono hJ le_rfl))
    obtain ⟨t, htJ, hPt⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae
        (μ := volume) (s := J)
        (ne_of_gt ((Measure.measure_Ioo_pos volume).2 hleft)) hPj
    refine ⟨t, ?_, ?_⟩
    · exact ⟨hJ htJ, hPt⟩
    · exact lt_of_le_of_lt (le_max_right a c) htJ.1
  have hSupper : b ∈ upperBounds S := by
    intro t htS
    exact htS.1.2.le
  have hSnonempty : S.Nonempty := by
    obtain ⟨t, htS, _⟩ := hcofinal a hab
    exact ⟨t, htS⟩
  have hSleast : b ∈ lowerBounds (upperBounds S) := by
    intro y hy
    by_contra hnot
    have hyb : y < b := lt_of_not_ge hnot
    obtain ⟨t, htS, hyt⟩ := hcofinal y hyb
    exact (not_lt_of_ge (hy htS)) hyt
  have hLUB : IsLUB S b := ⟨hSupper, hSleast⟩
  have hbnot : b ∉ S := by
    rintro ⟨ht, _⟩
    exact (lt_irrefl b ht.2)
  obtain ⟨s, hsStrict, hslt, hsTendsto, hsMem⟩ :=
    hLUB.exists_seq_strictMono_tendsto_of_notMem hbnot hSnonempty
  refine ⟨s, hsStrict, hsTendsto, ?_⟩
  intro j
  exact hsMem j

private theorem dr9_two_donor_sets {n : ℕ} (D : Set (PParabolic.Space n))
    (u : PParabolic.Space n × ℝ → ℝ) (s m omega : ℝ)
    (hbound : ∀ᵐ x ∂volume.restrict D,
      m ≤ u (x,s) ∧ u (x,s) ≤ m + omega) :
    (∀ᵐ x ∂volume.restrict D,
      omega/2 ≤ u (x,s)-m ∨ omega/2 ≤ m+omega-u (x,s)) ∧
    ((volume.restrict D).real {x | omega/2 ≤ u (x,s)-m} ≥
        (volume.restrict D).real univ / 2 ∨
      (volume.restrict D).real {x | omega/2 ≤ m+omega-u (x,s)} ≥
        (volume.restrict D).real univ / 2) := by
  let A : Set (PParabolic.Space n) := {x | omega/2 ≤ u (x,s)-m}
  let B : Set (PParabolic.Space n) := {x | omega/2 ≤ m+omega-u (x,s)}
  have hcover : ∀ᵐ x ∂volume.restrict D, x ∈ A ∨ x ∈ B := by
    filter_upwards [hbound] with x hx
    rcases hx with ⟨hlo, hhi⟩
    by_cases hmid : omega/2 ≤ u (x,s)-m
    · exact Or.inl hmid
    · right
      have hlt : u (x,s)-m < omega/2 := lt_of_not_ge hmid
      dsimp [B]
      nlinarith
  have hhalf := dr9_measure_real_half_of_ae_union
    (volume.restrict D) A B hcover
  have hcover' : ∀ᵐ x ∂volume.restrict D,
      omega/2 ≤ u (x,s)-m ∨ omega/2 ≤ m+omega-u (x,s) := by
    filter_upwards [hcover] with x hx
    simpa only [A, B, Set.mem_ofPred_eq] using hx
  exact ⟨hcover', by simpa [A, B] using hhalf⟩

private theorem dr9_step2_claim1_of_witnesses {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (eta delta epsilon b c lambda K beta theta : ℝ)
    (hStep1NumericProjection : 0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧
      c = (if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta) ∧
      lambda = (if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon) ∧
      0 < c ∧ 0 < lambda ∧ lambda < 1 ∧
      K = 2*c*4^(p.val-2) ∧ beta = (1-lambda)/2 ∧ theta = 1-eta/4 ∧
      0 < K ∧ 0 < beta ∧ beta < 1 ∧ 0 < theta ∧ theta < 1 ∧
      ∀ omega' r' : ℝ, 0 < omega' → 0 < r' →
        c*(omega'/4)^(2-p.val)*r'^p.val =
          (K*omega'^(2-p.val)*r'^p.val)/2)
    (omega : ℝ) (homega : 0 < omega) (r : ℝ) (hr : 0 < r)
    (H : ℝ) (hH : H = K*omega^(2-p.val)*r^p.val)
    (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (y : PParabolic.Space n) (e m : ℝ)
    (hcontain : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U)
    (hbounds : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
        m ≤ u z ∧ u z ≤ m+omega) :
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y = Metric.ball y (16*r) ∧
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y = Metric.ball y r ∧
    ∃ F : ℝ → Lp ℝ 1 (volume.restrict (Metric.ball y (16*r))),
      (∀ᵐ s ∂volume.restrict (Ioo (e-H) (e-H/2)),
        Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
          ‖(Ioo (e-H) e).indicator F t - F s‖)
            (𝓝[>] 0) (𝓝 0) ∧
        (F s : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
          (fun x => u (x,s)) ∧
        ∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
          m ≤ u (x,s) ∧ u (x,s) ≤ m+omega) ∧
      ∃ s0 : ℕ → ℝ, ∃ k : ℕ → ℕ,
        StrictMono s0 ∧ Tendsto s0 atTop (𝓝 (e-H/2)) ∧
      (∀ j, s0 j ∈ Ioo (e-H) (e-H/2) ∧
          Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall (s0 j) rho,
            ‖(Ioo (e-H) e).indicator F t - F (s0 j)‖)
              (𝓝[>] 0) (𝓝 0) ∧
          (F (s0 j) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
            (fun x => u (x,s0 j)) ∧
          (∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
            m ≤ u (x,s0 j) ∧ u (x,s0 j) ≤ m+omega) ∧
          (∀ᵐ x ∂volume.restrict (Metric.ball y r),
            omega/2 ≤ u (x,s0 j)-m ∨ omega/2 ≤ m+omega-u (x,s0 j)) ∧
          ((volume.restrict (Metric.ball y r)).real
              {x | omega/2 ≤ u (x,s0 j)-m} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2 ∨
            (volume.restrict (Metric.ball y r)).real
              {x | omega/2 ≤ m+omega-u (x,s0 j)} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2)) ∧
        StrictMono k ∧
        ((∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/2 ≤ u (x,s0 (k j))-m} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2) ∨
          ∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/2 ≤ m+omega-u (x,s0 (k j))} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2) := by
  rcases hStep1NumericProjection with ⟨heta, heta1, hdelta, hdelta1, hepsilon, hepsilon1,
    hb, hc, hlam, hcpos, hlam0, hlam1, hK, hbeta, htheta, hKpos,
    hbeta0, hbeta1, htheta0, htheta1, hclock⟩
  have hHpos : 0 < H := by
    rw [hH]
    exact mul_pos (mul_pos hKpos
      (Real.rpow_pos_of_pos homega _)) (Real.rpow_pos_of_pos hr _)
  have htime : e-H < e := by linarith
  have htimehalf : e-H < e-H/2 := by linarith
  have htimehalf_top : e-H/2 < e := by linarith
  have hR : 0 < 16*r := by positivity
  have hcubeBall : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y = Metric.ball y (16*r) :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hR y
  have hcubeBall1 : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y = Metric.ball y r := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hr y
  have hcoverBall : closure (Metric.ball y (16*r)) ×ˢ Icc (e-H) e ⊆ U := by
    simpa only [← hcubeBall] using hcontain
  have houterCylinder : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Metric.ball y (16*r)) (e-H) e,
      m ≤ u z ∧ u z ≤ m+omega := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      Measure.volume_eq_prod, hcubeBall] using hbounds
  obtain ⟨F, _hFint, hFsec, hFleb, hFbound, _hFuniq⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr92_trace_step p U u hu y (16*r) hR (e-H) e htime hcoverBall
  have hFbound' := hFbound m (m+omega) houterCylinder
  have hBoundsTime : ∀ᵐ s ∂volume.restrict (Ioo (e-H) e),
      ∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
        m ≤ u (x,s) ∧ u (x,s) ≤ m+omega := by
    filter_upwards [hFbound', hFsec] with s hs hb
    filter_upwards [hs, hb] with x hx hxeq
    rw [← hxeq]
    exact hx
  have hGoodFull : ∀ᵐ s ∂volume.restrict (Ioo (e-H) e),
      Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
        ‖(Ioo (e-H) e).indicator F t - F s‖)
          (𝓝[>] 0) (𝓝 0) ∧
      (F s : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
        (fun x => u (x,s)) ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
        m ≤ u (x,s) ∧ u (x,s) ≤ m+omega := by
    filter_upwards [hFleb, hFsec, hBoundsTime] with s hleb hsec hbound
    exact ⟨hleb, hsec, hbound⟩
  let a : ℝ := e-H
  let btime : ℝ := e-H/2
  have hintervalSub : Ioo a btime ⊆ Ioo (e-H) e := by
    intro s hs
    exact ⟨hs.1, hs.2.trans htimehalf_top⟩
  have hGoodRestrict : ∀ᵐ s ∂volume.restrict (Ioo a btime),
      Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
        ‖(Ioo (e-H) e).indicator F t - F s‖)
          (𝓝[>] 0) (𝓝 0) ∧
      (F s : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
        (fun x => u (x,s)) ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
        m ≤ u (x,s) ∧ u (x,s) ≤ m+omega :=
    hGoodFull.filter_mono (ae_mono (Measure.restrict_mono hintervalSub le_rfl))
  let D16 : Set (PParabolic.Space n) := Metric.ball y (16*r)
  let D1 : Set (PParabolic.Space n) := Metric.ball y r
  have hGoodDonor : ∀ᵐ s ∂volume.restrict (Ioo a btime),
      Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
        ‖(Ioo (e-H) e).indicator F t - F s‖)
          (𝓝[>] 0) (𝓝 0) ∧
      (F s : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D16] (fun x => u (x,s)) ∧
      (∀ᵐ x ∂volume.restrict D16,
        m ≤ u (x,s) ∧ u (x,s) ≤ m+omega) ∧
      (∀ᵐ x ∂volume.restrict D1,
        omega/2 ≤ u (x,s)-m ∨ omega/2 ≤ m+omega-u (x,s)) ∧
      ((volume.restrict D1).real {x | omega/2 ≤ u (x,s)-m} ≥
          (volume.restrict D1).real univ / 2 ∨
        (volume.restrict D1).real {x | omega/2 ≤ m+omega-u (x,s)} ≥
          (volume.restrict D1).real univ / 2) := by
    filter_upwards [hGoodRestrict] with s ⟨hleb, hsec, hbound⟩
    have hboundSmall : ∀ᵐ x ∂volume.restrict D1,
        m ≤ u (x,s) ∧ u (x,s) ≤ m+omega := by
      have hsub : D1 ⊆ D16 := by
        intro x hx
        apply Metric.mem_ball.mpr
        have hx' : dist x y < r := Metric.mem_ball.mp hx
        exact lt_of_lt_of_le hx' (by nlinarith [hr])
      exact hbound.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    obtain ⟨hcover, hhalf⟩ := dr9_two_donor_sets D1 u s m omega hboundSmall
    exact ⟨hleb, hsec, hbound, hcover, hhalf⟩
  obtain ⟨s0, hs0Strict, hs0Tendsto, hs0Good⟩ :=
    dr9_exists_strictMono_tendsto_of_ae htimehalf hGoodDonor
  let chooseA : ℕ → Prop := fun j =>
    (volume.restrict D1).real {x | omega/2 ≤ u (x,s0 j)-m} ≥
      (volume.restrict D1).real univ / 2
  let chooseB : ℕ → Prop := fun j =>
    (volume.restrict D1).real {x | omega/2 ≤ m+omega-u (x,s0 j)} ≥
      (volume.restrict D1).real univ / 2
  have hchoices : Set.ofPred chooseA ∪ Set.ofPred chooseB = Set.univ := by
    ext j
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (hs0Good j).2.2.2.2.2
  by_cases hAinf : (Set.ofPred chooseA).Infinite
  · let k : ℕ → ℕ := Nat.nth chooseA
    have hk : StrictMono k := Nat.nth_strictMono hAinf
    have hkA : ∀ j, chooseA (k j) := by
      intro j
      have hj : k j ∈ Set.ofPred chooseA := by
        rw [← Nat.range_nth_of_infinite hAinf]
        exact ⟨j, rfl⟩
      exact hj
    refine ⟨hcubeBall, hcubeBall1, F, ?_, s0, k, ?_, ?_, ?_, hk, Or.inl hkA⟩
    · simpa [a,btime] using hGoodRestrict
    · exact hs0Strict
    · simpa [btime] using hs0Tendsto
    · intro j
      rcases hs0Good j with ⟨hmem, hleb, hsec, hbound, hcover, hhalf⟩
      refine ⟨?_, hleb, hsec, hbound, hcover, hhalf⟩
      simpa [a,btime] using hmem
  · have hAfin : (Set.ofPred chooseA).Finite := by
      by_contra hnot
      exact hAinf hnot
    have hBinf : (Set.ofPred chooseB).Infinite := by
      by_contra hnot
      have hBfin : (Set.ofPred chooseB).Finite := by
        by_contra hnotfin
        exact hnot hnotfin
      have hUfin : (Set.univ : Set ℕ).Finite := by
        simpa [hchoices] using hAfin.union hBfin
      exact Set.infinite_univ hUfin
    let k : ℕ → ℕ := Nat.nth chooseB
    have hk : StrictMono k := Nat.nth_strictMono hBinf
    have hkB : ∀ j, chooseB (k j) := by
      intro j
      have hj : k j ∈ Set.ofPred chooseB := by
        rw [← Nat.range_nth_of_infinite hBinf]
        exact ⟨j, rfl⟩
      exact hj
    refine ⟨hcubeBall, hcubeBall1, F, ?_, s0, k, ?_, ?_, ?_, hk, Or.inr hkB⟩
    · simpa [a,btime] using hGoodRestrict
    · exact hs0Strict
    · simpa [btime] using hs0Tendsto
    · intro j
      rcases hs0Good j with ⟨hmem, hleb, hsec, hbound, hcover, hhalf⟩
      refine ⟨?_, hleb, hsec, hbound, hcover, hhalf⟩
      simpa [a,btime] using hmem

/-- The constants for the positivity estimate are fixed before the solution
and cylinder data, and the estimate holds for each such datum. -/
private theorem dr9_step2_claim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ eta delta epsilon b c lambda K beta vartheta : ℝ,
      (0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧ 0 < c ∧
      0 < lambda ∧ lambda < 1 ∧ 0 < K ∧
      0 < beta ∧ beta < 1 ∧ 0 < vartheta ∧ vartheta < 1 ∧
      c = (if 2 < p.val then
        b^(p.val-2) * eta^(2-p.val) * delta else delta) ∧
      (∀ M r : ℝ, 0 < M → 0 < r →
        (if 2 < p.val then
          b^(p.val-2)*(eta*M)^(2-p.val)*delta*r^p.val
         else if p.val = 2 then delta*r^(2:ℝ)
         else delta*M^(2-p.val)*r^p.val) =
          c*M^(2-p.val)*r^p.val) ∧
      lambda = (if 2 ≤ p.val then (1/2 : ℝ) else 1-epsilon) ∧
      (∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U u →
          let T : ℝ := if 2 < p.val then
              b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
            else if p.val = 2 then delta*rho^(2:ℝ)
            else delta*M^(2-p.val)*rho^p.val
          let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Ioo s (s+T)),
            0 ≤ u z) →
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Icc s (s+T) ⊆ U →
          Integrable (fun x : PParabolic.Space n => u (x,s))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
          (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
            ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < e*h) →
          volume.real
              ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
            (1/2 : ℝ) *
              (volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
              Ioo (s+lambda*T) (s+T)),
            eta*M ≤ u z) ∧
      K = 2*c*4^(p.val-2) ∧ beta = (1-lambda)/2 ∧
      vartheta = 1-eta/4 ∧
      ∀ omega r : ℝ, 0 < omega → 0 < r →
        let M : ℝ := omega/4
        let H : ℝ := K*omega^(2-p.val)*r^p.val
        let T : ℝ := c*M^(2-p.val)*r^p.val
        T = H/2) ∧
    ∀ (omega : ℝ) (_homega : 0 < omega) (r : ℝ) (_hr : 0 < r)
      (H : ℝ) (_hH : H = K*omega^(2-p.val)*r^p.val)
      (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
      (_hu : PParabolic.IsWeakSolution p U u) (y : PParabolic.Space n) (e m : ℝ),
      closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m+omega) →
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y = Metric.ball y (16*r) ∧
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y = Metric.ball y r ∧
    ∃ F : ℝ → Lp ℝ 1 (volume.restrict (Metric.ball y (16*r))),
      (∀ᵐ s ∂volume.restrict (Ioo (e-H) (e-H/2)),
        Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
          ‖(Ioo (e-H) e).indicator F t - F s‖)
            (𝓝[>] 0) (𝓝 0) ∧
        (F s : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
          (fun x => u (x,s)) ∧
        ∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
          m ≤ u (x,s) ∧ u (x,s) ≤ m+omega) ∧
      ∃ s0 : ℕ → ℝ, ∃ k : ℕ → ℕ,
        StrictMono s0 ∧ Tendsto s0 atTop (𝓝 (e-H/2)) ∧
        (∀ j, s0 j ∈ Ioo (e-H) (e-H/2) ∧
          Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall (s0 j) rho,
            ‖(Ioo (e-H) e).indicator F t - F (s0 j)‖)
              (𝓝[>] 0) (𝓝 0) ∧
          (F (s0 j) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
            (fun x => u (x,s0 j)) ∧
          (∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
            m ≤ u (x,s0 j) ∧ u (x,s0 j) ≤ m+omega) ∧
          (∀ᵐ x ∂volume.restrict (Metric.ball y r),
            omega/2 ≤ u (x,s0 j)-m ∨ omega/2 ≤ m+omega-u (x,s0 j)) ∧
          ((volume.restrict (Metric.ball y r)).real
              {x | omega/2 ≤ u (x,s0 j)-m} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2 ∨
            (volume.restrict (Metric.ball y r)).real
              {x | omega/2 ≤ m+omega-u (x,s0 j)} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2)) ∧
        StrictMono k ∧
        ((∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/2 ≤ u (x,s0 (k j))-m} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2) ∨
          ∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/2 ≤ m+omega-u (x,s0 (k j))} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2) := by
  obtain ⟨eta, delta, epsilon, b, c, lambda, K, beta, vartheta,
      hStep1Body⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr9_step1 hn p
  have hStep1BodyCopy := hStep1Body
  refine ⟨eta, delta, epsilon, b, c, lambda, K, beta, vartheta,
    hStep1BodyCopy, ?_⟩
  intro omega _homega r _hr H _hH U u _hu y e m hcontain hbounds
  exact dr9_step2_claim1_of_witnesses hn p eta delta epsilon b c lambda K
    beta vartheta (by
      rcases hStep1Body with ⟨heta, heta1, hdelta, hdelta1,
        hepsilon, hepsilon1, hb, hcpos, hlam0, hlam1, hKpos,
        hbeta0, hbeta1, hvartheta0, hvartheta1, hc, _hscale, hlam,
        _hDRPOS, hK, hbeta, hvartheta, hhalfClock⟩
      have hclock : ∀ omega' r' : ℝ, 0 < omega' → 0 < r' →
          c*(omega'/4)^(2-p.val)*r'^p.val =
            (K*omega'^(2-p.val)*r'^p.val)/2 := by
        intro omega' r' homega' hr'
        simpa using hhalfClock omega' r' homega' hr'
      exact ⟨heta, heta1, hdelta, hdelta1, hepsilon, hepsilon1, hb, hc,
        hlam, hcpos, hlam0, hlam1, hK, hbeta, hvartheta, hKpos,
        hbeta0, hbeta1, hvartheta0, hvartheta1, hclock⟩)
    omega _homega r _hr H _hH U u _hu y e m
    hcontain hbounds

/-- The selected signed supersolution and its source gradient are identified
with those of the original solution. -/
private theorem dr9_step2_of_witnesses {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (eta delta epsilon b c lambda K beta theta : ℝ)
    (hStep1NumericProjection : 0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧
      c = (if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta) ∧
      lambda = (if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon) ∧
      0 < c ∧ 0 < lambda ∧ lambda < 1 ∧
      K = 2*c*4^(p.val-2) ∧ beta = (1-lambda)/2 ∧ theta = 1-eta/4 ∧
      0 < K ∧ 0 < beta ∧ beta < 1 ∧ 0 < theta ∧ theta < 1 ∧
      ∀ omega' r' : ℝ, 0 < omega' → 0 < r' →
        c*(omega'/4)^(2-p.val)*r'^p.val =
          (K*omega'^(2-p.val)*r'^p.val)/2)
    (omega : ℝ) (homega : 0 < omega) (r : ℝ) (hr : 0 < r)
    (H : ℝ) (hH : H = K*omega^(2-p.val)*r^p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p U u)
    (y : PParabolic.Space n) (e m : ℝ)
    (hcontain : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U)
    (hbounds : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e),
      m ≤ u z ∧ u z ≤ m+omega) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y = Metric.ball y (16*r) ∧
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y = Metric.ball y r ∧
    ∃ F : ℝ → Lp ℝ 1 (volume.restrict (Metric.ball y (16*r))),
      (∀ᵐ s ∂volume.restrict (Ioo (e-H) (e-H/2)),
        Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
          ‖(Ioo (e-H) e).indicator F t - F s‖)
            (𝓝[>] 0) (𝓝 0) ∧
        (F s : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
          (fun x => u (x,s)) ∧
        ∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
          m ≤ u (x,s) ∧ u (x,s) ≤ m+omega) ∧
      ∃ s0 : ℕ → ℝ, ∃ k : ℕ → ℕ,
        StrictMono s0 ∧ Tendsto s0 atTop (𝓝 (e-H/2)) ∧
        (∀ j, s0 j ∈ Ioo (e-H) (e-H/2) ∧
          Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall (s0 j) rho,
            ‖(Ioo (e-H) e).indicator F t - F (s0 j)‖)
              (𝓝[>] 0) (𝓝 0) ∧
          (F (s0 j) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
            (fun x => u (x,s0 j)) ∧
          (∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
            m ≤ u (x,s0 j) ∧ u (x,s0 j) ≤ m+omega) ∧
          (∀ᵐ x ∂volume.restrict (Metric.ball y r),
            omega/2 ≤ u (x,s0 j)-m ∨ omega/2 ≤ m+omega-u (x,s0 j)) ∧
          ((volume.restrict (Metric.ball y r)).real
              {x | omega/2 ≤ u (x,s0 j)-m} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2 ∨
            (volume.restrict (Metric.ball y r)).real
              {x | omega/2 ≤ m+omega-u (x,s0 j)} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2)) ∧
        StrictMono k ∧
        (((∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/2 ≤ u (x,s0 (k j))-m} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2) ∧
          PParabolic.IsWeakSupersolutionWith p U (fun z => u z-m) G ∧
          PParabolic.IsWeakSupersolution p U (fun z => u z-m) ∧
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ u z-m) ∧
          ∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/4 ≤ u (x,s0 (k j))-m} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2) ∨
          ((∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/2 ≤ m+omega-u (x,s0 (k j))} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2) ∧
          PParabolic.IsWeakSupersolutionWith p U (fun z => m+omega-u z) (fun z => -G z) ∧
          PParabolic.IsWeakSupersolution p U (fun z => m+omega-u z) ∧
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ m+omega-u z) ∧
          ∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/4 ≤ m+omega-u (x,s0 (k j))} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2))) := by
  let huOrig := hu
  obtain ⟨_, G, hG, _⟩ := hu
  have hClaim1 := dr9_step2_claim1_of_witnesses hn p eta delta epsilon b c lambda K beta theta
    hStep1NumericProjection omega homega r hr H hH U u huOrig y e m hcontain hbounds
  rcases hClaim1 with ⟨hcubeBall, hcubeBall1, F, hGood, s0, k,
    hs0Strict, hs0Tendsto, hAt, hk, hSign⟩
  have hrawA : PParabolic.IsWeakSupersolutionWith p U (fun z => u z-m) G :=
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr92_signs_claim p U hU u huOrig G hG m).1
  have hrawB : PParabolic.IsWeakSupersolutionWith p U
      (fun z => m+omega-u z) (fun z => -G z) :=
    (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr92_signs_claim p U hU u huOrig G hG (m+omega)).2
  have hweakA : PParabolic.IsWeakSupersolution p U (fun z => u z-m) :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU (fun z => u z-m)).mpr
      ⟨G, hrawA⟩
  have hweakB : PParabolic.IsWeakSupersolution p U (fun z => m+omega-u z) :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU (fun z => m+omega-u z)).mpr
      ⟨fun z => -G z, hrawB⟩
  have hnonnegA : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ u z-m := by
    filter_upwards [hbounds] with z hz
    exact sub_nonneg.mpr hz.1
  have hnonnegB : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ m+omega-u z := by
    filter_upwards [hbounds] with z hz
    exact sub_nonneg.mpr hz.2
  let : IsFiniteMeasure (volume.restrict (Metric.ball y r)) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  refine ⟨G, hG, hcubeBall, hcubeBall1, F, hGood, s0, k, hs0Strict,
    hs0Tendsto, hAt, hk, ?_⟩
  rcases hSign with hA | hB
  · have hlevel : ∀ j, (volume.restrict (Metric.ball y r)).real
        {x | omega/4 ≤ u (x,s0 (k j))-m} ≥
          (volume.restrict (Metric.ball y r)).real univ / 2 := by
      intro j
      have hsubset : {x | omega/2 ≤ u (x,s0 (k j))-m} ⊆
          {x | omega/4 ≤ u (x,s0 (k j))-m} := by
        intro x hx
        change omega/2 ≤ u (x,s0 (k j))-m at hx
        change omega/4 ≤ u (x,s0 (k j))-m
        have hquarter : omega/4 ≤ omega/2 := by nlinarith [homega]
        exact hquarter.trans hx
      have hmono := measureReal_mono
        (μ := volume.restrict (Metric.ball y r)) hsubset
      exact le_trans (hA j) hmono
    exact Or.inl ⟨hA, hrawA, hweakA, hnonnegA, hlevel⟩
  · have hlevel : ∀ j, (volume.restrict (Metric.ball y r)).real
        {x | omega/4 ≤ m+omega-u (x,s0 (k j))} ≥
          (volume.restrict (Metric.ball y r)).real univ / 2 := by
      intro j
      have hsubset : {x | omega/2 ≤ m+omega-u (x,s0 (k j))} ⊆
          {x | omega/4 ≤ m+omega-u (x,s0 (k j))} := by
        intro x hx
        change omega/2 ≤ m+omega-u (x,s0 (k j)) at hx
        change omega/4 ≤ m+omega-u (x,s0 (k j))
        have hquarter : omega/4 ≤ omega/2 := by nlinarith [homega]
        exact hquarter.trans hx
      have hmono := measureReal_mono
        (μ := volume.restrict (Metric.ball y r)) hsubset
      exact le_trans (hB j) hmono
    exact Or.inr ⟨hB, hrawB, hweakB, hnonnegB, hlevel⟩

set_option linter.dupNamespace false in
/-- The sign-change estimate uses one fixed positivity witness for all source
data and the corresponding signed supersolution. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr9_step2 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ eta delta epsilon b c lambda K beta vartheta : ℝ,
      (0 < eta ∧ eta < 1 ∧ 0 < delta ∧ delta < 1 ∧
      0 < epsilon ∧ epsilon < 1 ∧ 1 < b ∧ 0 < c ∧
      0 < lambda ∧ lambda < 1 ∧ 0 < K ∧
      0 < beta ∧ beta < 1 ∧ 0 < vartheta ∧ vartheta < 1 ∧
      c = (if 2 < p.val then
        b^(p.val-2) * eta^(2-p.val) * delta else delta) ∧
      (∀ M r : ℝ, 0 < M → 0 < r →
        (if 2 < p.val then
          b^(p.val-2)*(eta*M)^(2-p.val)*delta*r^p.val
         else if p.val = 2 then delta*r^(2:ℝ)
         else delta*M^(2-p.val)*r^p.val) =
          c*M^(2-p.val)*r^p.val) ∧
      lambda = (if 2 ≤ p.val then (1/2 : ℝ) else 1-epsilon) ∧
      (∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U u →
          let T : ℝ := if 2 < p.val then
              b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
            else if p.val = 2 then delta*rho^(2:ℝ)
            else delta*M^(2-p.val)*rho^p.val
          let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Ioo s (s+T)),
            0 ≤ u z) →
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ
            Icc s (s+T) ⊆ U →
          Integrable (fun x : PParabolic.Space n => u (x,s))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
          (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
            ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < e*h) →
          volume.real
              ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
            (1/2 : ℝ) *
              (volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
              Ioo (s+lambda*T) (s+T)),
            eta*M ≤ u z) ∧
      K = 2*c*4^(p.val-2) ∧ beta = (1-lambda)/2 ∧
      vartheta = 1-eta/4 ∧
      ∀ omega r : ℝ, 0 < omega → 0 < r →
        let M : ℝ := omega/4
        let H : ℝ := K*omega^(2-p.val)*r^p.val
        let T : ℝ := c*M^(2-p.val)*r^p.val
        T = H/2) ∧
    ∀ (omega : ℝ) (_homega : 0 < omega) (r : ℝ) (_hr : 0 < r)
      (H : ℝ) (_hH : H = K*omega^(2-p.val)*r^p.val)
      (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U)
      (u : PParabolic.Space n × ℝ → ℝ) (_hu : PParabolic.IsWeakSolution p U u)
      (y : PParabolic.Space n) (e m : ℝ),
      closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ Icc (e-H) e ⊆ U →
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), m ≤ u z ∧ u z ≤ m+omega) →
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y = Metric.ball y (16*r) ∧
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y = Metric.ball y r ∧
    ∃ F : ℝ → Lp ℝ 1 (volume.restrict (Metric.ball y (16*r))),
      (∀ᵐ s ∂volume.restrict (Ioo (e-H) (e-H/2)),
        Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall s rho,
          ‖(Ioo (e-H) e).indicator F t - F s‖)
            (𝓝[>] 0) (𝓝 0) ∧
        (F s : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
          (fun x => u (x,s)) ∧
        ∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
          m ≤ u (x,s) ∧ u (x,s) ≤ m+omega) ∧
      ∃ s0 : ℕ → ℝ, ∃ k : ℕ → ℕ,
        StrictMono s0 ∧ Tendsto s0 atTop (𝓝 (e-H/2)) ∧
        (∀ j, s0 j ∈ Ioo (e-H) (e-H/2) ∧
          Tendsto (fun rho : ℝ => ⨍ t in Metric.closedBall (s0 j) rho,
            ‖(Ioo (e-H) e).indicator F t - F (s0 j)‖)
              (𝓝[>] 0) (𝓝 0) ∧
          (F (s0 j) : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (Metric.ball y (16*r))]
            (fun x => u (x,s0 j)) ∧
          (∀ᵐ x ∂volume.restrict (Metric.ball y (16*r)),
            m ≤ u (x,s0 j) ∧ u (x,s0 j) ≤ m+omega) ∧
          (∀ᵐ x ∂volume.restrict (Metric.ball y r),
            omega/2 ≤ u (x,s0 j)-m ∨ omega/2 ≤ m+omega-u (x,s0 j)) ∧
          ((volume.restrict (Metric.ball y r)).real
              {x | omega/2 ≤ u (x,s0 j)-m} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2 ∨
            (volume.restrict (Metric.ball y r)).real
              {x | omega/2 ≤ m+omega-u (x,s0 j)} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2)) ∧
        StrictMono k ∧
        (((∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/2 ≤ u (x,s0 (k j))-m} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2) ∧
          PParabolic.IsWeakSupersolutionWith p U (fun z => u z-m) G ∧
          PParabolic.IsWeakSupersolution p U (fun z => u z-m) ∧
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ u z-m) ∧
          ∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/4 ≤ u (x,s0 (k j))-m} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2) ∨
          ((∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/2 ≤ m+omega-u (x,s0 (k j))} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2) ∧
          PParabolic.IsWeakSupersolutionWith p U (fun z => m+omega-u z) (fun z => -G z) ∧
          PParabolic.IsWeakSupersolution p U (fun z => m+omega-u z) ∧
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-H) e), 0 ≤ m+omega-u z) ∧
          ∀ j, (volume.restrict (Metric.ball y r)).real
            {x | omega/4 ≤ m+omega-u (x,s0 (k j))} ≥
              (volume.restrict (Metric.ball y r)).real univ / 2))) := by
  obtain ⟨eta, delta, epsilon, b, c, lambda, K, beta, vartheta,
      hStep1Body, _⟩ := Wiener.Resolutivity.Regularity.dr9_step2_claim1 hn p
  refine ⟨eta, delta, epsilon, b, c, lambda, K, beta, vartheta,
    hStep1Body, ?_⟩
  intro omega _homega r _hr H _hH U _hU u _hu y e m hcontain hbounds
  exact Wiener.Resolutivity.Regularity.dr9_step2_of_witnesses hn p eta delta epsilon b c lambda K beta
    vartheta (by
      rcases hStep1Body with ⟨heta, heta1, hdelta, hdelta1,
        hepsilon, hepsilon1, hb, hcpos, hlam0, hlam1, hKpos,
        hbeta0, hbeta1, hvartheta0, hvartheta1, hc, _hscale, hlam,
        _hDRPOS, hK, hbeta, hvartheta, hhalfClock⟩
      have hclock : ∀ omega' r' : ℝ, 0 < omega' → 0 < r' →
          c*(omega'/4)^(2-p.val)*r'^p.val =
            (K*omega'^(2-p.val)*r'^p.val)/2 := by
        intro omega' r' homega' hr'
        simpa using hhalfClock omega' r' homega' hr'
      exact ⟨heta, heta1, hdelta, hdelta1, hepsilon, hepsilon1, hb, hc,
        hlam, hcpos, hlam0, hlam1, hK, hbeta, hvartheta, hKpos,
        hbeta0, hbeta1, hvartheta0, hvartheta1, hclock⟩)
    omega _homega r _hr H _hH U _hU u _hu y e m hcontain hbounds

end Wiener.Resolutivity.Regularity
