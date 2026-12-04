/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.ParabolicCapacity
public import PParabolic.GeneralReference.VariationalCapacity

import PParabolic.Capacity.Variational.FiniteEnergyComparison
import PParabolic.Capacity.Variational.LargeWindowComparison
import PParabolic.Capacity.Variational.RayCutoff
import PParabolic.Capacity.Variational.TimeTranslation
import PParabolic.Capacity.Variational.TruncatedCost
import PParabolic.GeneralReference.Capacity.TimeChange
import PParabolic.GeneralReference.Capacity.TimeScaling

/-! The unit-height infinite-horizon variational capacity comparison. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

noncomputable section

namespace PParabolic.GeneralReference

private theorem infinite_horizon_ray_bound_bottom_zero {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (C : ℝ)
    (houter : ∀ d : CapacityDatum n,
      d.bottom = 0 → d.height = 1 →
        ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
          finiteVariationalCapacity p d.domain T d.compactSet ≤
            ENNReal.ofReal C * parabolicCapacity hn p
              ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d)
    (d : CapacityDatum n) (hbottom : d.bottom = 0)
    (hheight : d.height = 1) :
    variationalCapacity p hp d.domain 0 d.compactSet
      d.isCompact (fun _ hz => ⟨(d.subset hz).1, by
        simpa [hbottom] using (d.subset hz).2.1⟩) ≤
      ENNReal.ofReal C * parabolicCapacity hn p
        ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d := by
  classical
  let M : ℝ≥0∞ := ENNReal.ofReal C * parabolicCapacity hn p
    ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d
  by_cases hMtop : M = ⊤
  · simp [M, hMtop]
  · obtain ⟨T₀, hT₀pos, houterd⟩ := houter d hbottom hheight
    have hMrepr : ENNReal.ofReal M.toReal = M := ENNReal.ofReal_toReal hMtop
    have happrox :
        variationalCapacity p hp d.domain 0 d.compactSet
          d.isCompact (fun _ hz => ⟨(d.subset hz).1, by
            simpa [hbottom] using (d.subset hz).2.1⟩) ≤ M := by
      apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _hMtop
      let e : ℝ := (ε : ℝ)
      have he : 0 < e := by exact_mod_cast hε
      let δ : ℝ := e / 2
      let B : ℝ := M.toReal + δ
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hB : 0 ≤ B := by
        dsimp [B]
        positivity
      have hBpos : 0 < B := by
        dsimp [B]
        positivity
      let L : ℝ := max 1 (Real.sqrt B)
      have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hq : 2 - p.val < 0 := by linarith
      let q : ℝ := 2 - p.val
      have hLpow : 0 < Real.rpow L q := Real.rpow_pos_of_pos hLpos q
      obtain ⟨R₀, hR₀, hcut⟩ :=
        infinite_horizon_cutoff_cost hn p hp d.domain B δ hB hδ
      let R : ℝ := max R₀ d.top
      have hR₀R : R₀ ≤ R := le_max_left _ _
      have htopR : d.top ≤ R := le_max_right _ _
      have hRpos : 0 < R := lt_of_lt_of_le hR₀ hR₀R
      let T : ℝ := max T₀ ((2 * R + 1) / Real.rpow L q)
      have hT₀le : T₀ ≤ T := le_max_left _ _
      have hTpos : 0 < T := lt_of_lt_of_le hT₀pos hT₀le
      have hTL : 2 * R + 1 ≤ T * Real.rpow L q := by
        calc
          2 * R + 1 = ((2 * R + 1) / Real.rpow L q) * Real.rpow L q := by
            rw [div_mul_cancel₀ _ hLpow.ne']
          _ ≤ T * Real.rpow L q :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hLpow.le
      have hfinite := houterd T hT₀le
      have hVlt : finiteVariationalCapacity p d.domain T d.compactSet <
          ENNReal.ofReal B := by
        calc
          _ ≤ M := hfinite
          _ < ENNReal.ofReal B := by
            rw [← hMrepr]
            exact (ENNReal.ofReal_lt_ofReal_iff hBpos).2 (by
              dsimp [B]
              linarith)
      unfold finiteVariationalCapacity at hVlt
      obtain ⟨a, ha, ha_lt⟩ := (sInf_lt_iff).mp hVlt
      rcases ha with ⟨f, S, lam, hf, hfc, hfsupp, hS, hmajor, hlam, haeq, hroot⟩
      have hlamSq : lam ^ 2 < B := by
        have hrootlt : ENNReal.ofReal (lam ^ 2) < ENNReal.ofReal B := by
          rw [← haeq]
          exact ha_lt
        exact (ENNReal.ofReal_lt_ofReal_iff hBpos).1 hrootlt
      have hchoose : ∃ H : ℝ, 2 * R < H ∧
          truncatedWCost p d.domain 0 H f ≤ ENNReal.ofReal B := by
        by_cases hlampos : 0 < lam
        · have hlamL : lam ≤ L := by
            dsimp [L]
            refine le_trans ?_ (le_max_right _ _)
            apply Real.le_sqrt_of_sq_le
            nlinarith [hlam, hlamSq]
          have hpow : Real.rpow L q ≤ Real.rpow lam q :=
            Real.rpow_le_rpow_of_nonpos hlampos hlamL hq.le
          refine ⟨T * Real.rpow lam q, ?_, ?_⟩
          · dsimp [q]
            calc
              2 * R < 2 * R + 1 := by linarith
              _ ≤ T * Real.rpow L q := hTL
              _ ≤ T * Real.rpow lam (2 - p.val) := by
                exact mul_le_mul_of_nonneg_left hpow hTpos.le
          · have hroot' := hroot
            simp [intrinsicEquationCost, hlampos] at hroot'
            have hcostEq : truncatedWCost p d.domain 0
                (T * Real.rpow lam q) f = ENNReal.ofReal (lam ^ 2) := by
              simpa [q] using hroot'.symm
            exact hcostEq.le.trans
              (le_of_lt ((ENNReal.ofReal_lt_ofReal_iff hBpos).2 hlamSq))
        · have hlamzero : lam = 0 := by linarith [hlam]
          have hcostS : truncatedWCost p d.domain 0 S f = 0 := by
            have hroot' := hroot
            simp [intrinsicEquationCost, hlamzero] at hroot'
            exact hroot'.symm
          let H : ℝ := max S (2 * R + 1)
          have h2RH : 2 * R < H := by
            dsimp [H]
            linarith [le_max_right S (2 * R + 1)]
          have hstab := truncatedWCost_eventually_constant
            p d.domain 0 S f hfc hfsupp H (le_max_left S (2 * R + 1))
          refine ⟨H, h2RH, ?_⟩
          rw [hstab, hcostS]
          exact bot_le
      obtain ⟨H, h2RH, hcost⟩ := hchoose
      have hfsuppU : tsupport f ⊆ d.domain.carrier ×ˢ (univ : Set ℝ) := by
        intro z hz
        exact ⟨(hfsupp hz).1, Set.mem_univ _⟩
      obtain ⟨hw, hwc, hws, hcutcost⟩ := hcut R H hR₀R h2RH f hf hfc hfsuppU hcost
      let w : Space n × ℝ → ℝ := fun z => _root_.PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff 0 R z.2 * f z
      have hηdata := _root_.PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff_spec 0 hRpos
      rcases hηdata with ⟨_Cη, _hCη, _hηsmooth, hηrange, hηone, _hηzero, _hηderiv⟩
      have hmajorRay : ∀ z ∈ continuation d.domain 0,
          d.compactSet.indicator (fun _ => (1 : ℝ)) z ≤ w z := by
        intro z hzU
        by_cases hzK : z ∈ d.compactSet
        · have hfin := hmajor z
          rw [Set.indicator_of_mem hzK] at hfin
          have hzt : z.2 ≤ R := by
            have hzsub := (d.subset hzK).2
            change z.2 ∈ Ioo d.bottom d.top at hzsub
            rw [hbottom] at hzsub
            exact (le_of_lt hzsub.2).trans htopR
          have hη := hηone z.2 (by simpa using hzt)
          have hwmajor : 1 ≤ w z := by
            dsimp [w]
            rw [hη]
            simpa using hfin
          simpa [Set.indicator_of_mem hzK] using hwmajor
        · have hfin := hmajor z
          rw [Set.indicator_of_notMem hzK] at hfin
          have hη := (hηrange z.2).1
          have hwnonneg : 0 ≤ w z := by
            dsimp [w]
            exact mul_nonneg hη hfin
          simpa [Set.indicator_of_notMem hzK] using hwnonneg
      let cw : {g : Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) g ∧ HasCompactSupport g ∧
          tsupport g ⊆ d.domain.carrier ×ˢ (univ : Set ℝ) ∧
          ∀ z ∈ continuation d.domain 0,
            d.compactSet.indicator (fun _ => (1 : ℝ)) z ≤ g z} :=
        ⟨w, hw, hwc, hws, hmajorRay⟩
      have hvar : variationalCapacity p hp d.domain 0 d.compactSet
          d.isCompact (fun _ hz => ⟨(d.subset hz).1, by
            simpa [hbottom] using (d.subset hz).2.1⟩) ≤
          horizonRayCost p d.domain 0 w := by
        unfold variationalCapacity
        refine le_trans (iInf_le _ cw) ?_
        rfl
      have hcostApprox : horizonRayCost p d.domain 0 w ≤
          ENNReal.ofReal B + ENNReal.ofReal δ := by
        exact hcutcost.trans (add_le_add hcost le_rfl)
      have heof : ENNReal.ofReal e = (ε : ℝ≥0∞) := by
        simp [e, ENNReal.ofReal_coe_nnreal]
      have hsum : ENNReal.ofReal B + ENNReal.ofReal δ = M + (ε : ℝ≥0∞) := by
        calc
          _ = ENNReal.ofReal (B + δ) := (ENNReal.ofReal_add hB hδ.le).symm
          _ = ENNReal.ofReal (M.toReal + e) := by
            congr 1
            dsimp [B, δ, e]
            ring
          _ = ENNReal.ofReal M.toReal + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), heof]
          _ = M + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_toReal hMtop]
      calc
        variationalCapacity p hp d.domain 0 d.compactSet
            d.isCompact (fun _ hz => ⟨(d.subset hz).1, by
              simpa [hbottom] using (d.subset hz).2.1⟩)
            ≤ horizonRayCost p d.domain 0 w := hvar
        _ ≤ ENNReal.ofReal B + ENNReal.ofReal δ := hcostApprox
        _ = M + (ε : ℝ≥0∞) := hsum
    simpa [M] using happrox

/-
The arbitrary-bottom theorem selects its coefficient once, then applies the
bottom-zero estimate to the scale-one translate and transports both the
variational capacity and measure mass with factor one.
-/
/-- AKP: one datum-independent coefficient bounds the literal ray
variational capacity by the parabolic measure mass on every unit-height datum. -/
theorem exists_variationalCapacity_le_mul_parabolicCapacity_unitHeight {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 1 < C ∧ ∀ (d : CapacityDatum n), d.height = 1 →
      let V := variationalCapacity p hp d.domain d.bottom d.compactSet
        d.isCompact (fun _ hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩)
      V ≤ ENNReal.ofReal C * parabolicCapacity hn p (Or.inr hp) d := by
  obtain ⟨C, hC, houter⟩ := infinite_horizon_finite_outer_bound hn p hp
  refine ⟨C, hC, ?_⟩
  intro d hheight
  dsimp
  let d₀ := CapacityDatum.amplitudeTimeChange p 1 d 1 (by norm_num) (by norm_num)
  have hbottom₀ : d₀.bottom = 0 := by simp [d₀, CapacityDatum.amplitudeTimeChange]
  have hheight₀ : d₀.height = 1 := by simp [d₀, CapacityDatum.amplitudeTimeChange]
  have htranslate := variationalCapacity_le_of_translate_bottom p hp d
  have hzero := infinite_horizon_ray_bound_bottom_zero hn p hp C houter
    d₀ hbottom₀ hheight₀
  have hmass := capacitaryMeasure_mass_time_change hn p
    ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d 1 1
    (by norm_num) (by norm_num) (by norm_num)
  rcases hmass with ⟨_, _, _, _, hcap, _, _, _, _⟩
  have hupdate :
      ({ d with height := (1 : ℝ), height_pos := by norm_num } :
        CapacityDatum n) = d := by
    cases d
    simp_all
  calc
    variationalCapacity p hp d.domain d.bottom d.compactSet
        d.isCompact (fun _ hz => ⟨(d.subset hz).1, (d.subset hz).2.1⟩)
        ≤ variationalCapacity p hp d₀.domain d₀.bottom d₀.compactSet
          d₀.isCompact (fun _ hz => ⟨(d₀.subset hz).1, (d₀.subset hz).2.1⟩) := by
      simpa [d₀] using htranslate
    _ ≤ ENNReal.ofReal C * parabolicCapacity hn p
        ((PParabolic.isWienerExponent_iff n p).2 (Or.inr hp)) d₀ := hzero
    _ = ENNReal.ofReal C * parabolicCapacity hn p (Or.inr hp) d := by
      congr 1
      simpa [d₀, CapacityDatum.amplitudeTimeChange, hheight, hupdate] using hcap.symm

end PParabolic.GeneralReference

end
