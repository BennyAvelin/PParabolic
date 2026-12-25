/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceKernel
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TracePositivity
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.GraphGeometry
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.Analysis.BochnerFoundations.ClosedSubspace
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.ZeroTraceIdeal
import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
public import PParabolic.Equation.Evolution.MonotonicityPairings
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
public import PParabolic.Equation.Evolution.CellReaction
public import PParabolic.Equation.Weak.ForcedEnergyEquation

/-! Boundary trace estimates and Dirichlet profiles for positive parts of Sobolev differences. -/
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Replacement
open Wiener.Evolution Wiener.BoundaryTrace

private theorem exists_unit_sobolevClass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D) :
    ∃ C : PParabolic.Sobolev p ho,
      ((C.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 1) ∧
      ((C.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0) ∧
      ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl C : PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] fun _ => 1) := by
  obtain ⟨chi,hchi,hcchi,_hs,_hr,hchi1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure) isOpen_univ (subset_univ (closure D))
  let C := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p ho chi hchi hcchi
  have hc : ∀ x ∈ closure D, chi x = 1 := subset_of_mem_nhdsSet hchi1
  refine ⟨C,?_,?_,?_⟩
  · filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p ho chi hchi hcchi).1,ae_restrict_mem ho.measurableSet] with x hx hD
    exact hx.trans (hc x (subset_closure hD))
  · filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p ho chi hchi hcchi).2,ae_restrict_mem ho.measurableSet] with x hx hD
    rw [hx]
    have he : chi =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := mem_nhdsSet_iff_forall.mp hchi1 x (subset_closure hD)
    unfold PParabolic.FunctionSpaces.smoothSpatialGradient
    rw [he.fderiv_eq]
    apply PiLp.ext
    intro i
    change (fderiv ℝ (fun _ : PParabolic.Space n => (1:ℝ)) x) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
    simp only [fderiv_const_apply,zero_apply]
  · filter_upwards [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p ho hb hl chi hchi hcchi,PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary D] with xi hx hD
    obtain ⟨x,hxD,rfl⟩ := hD
    exact hx.trans (hc x (frontier_subset_closure hxD))

private theorem spatialTrace_mono_ae {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b : PParabolic.Sobolev p ho) (hab : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, a.val.fst x ≤ b.val.fst x) :
    ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D, PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl a xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl b xi := by
  have hpos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (b-a).val.fst x := by
    filter_upwards [hab,Lp.coeFn_sub b.val.fst a.val.fst] with x hx hs
    exact hs.symm ▸ sub_nonneg.mpr hx
  have ht := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_nonneg hn p ho hb hl (b-a) hpos
  rw [map_sub] at ht
  filter_upwards [ht,Lp.coeFn_sub (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl b) (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl a)] with xi hx hs
  rw [hs] at hx
  exact sub_nonneg.mp hx

private theorem spatialTrace_positivePart_globalSmooth {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (phi : PParabolic.Space n → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hcphi : HasCompactSupport phi) :
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p ho phi hphi hcphi)) : PParabolic.HilbertVec n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun xi => max (phi xi.toVec) 0) := by
  obtain ⟨C,hCv,_hCg,hCt⟩ := exists_unit_sobolevClass hn p ho hb hl
  let Z := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p ho phi hphi hcphi
  let P := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass Z
  let eps : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have heps (j : ℕ) : 0 < eps j := by dsimp only [eps]; positivity
  have hepslim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let q : ℕ → ℝ → ℝ := fun j => PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox 0 (eps j)
  have hq (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (q j) := PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_contDiff_infty _ _
  have hq0 (j : ℕ) : q j 0 = 0 := PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox_zero _ _
  have hqerr (j : ℕ) (r : ℝ) : |q j r-max r 0| ≤ 2*eps j := by
    have hz : PParabolic.FunctionSpaces.Internal.SobolevTruncation.positiveApprox 0 (eps j) 0 = 0 := intervalIntegral.integral_same
    simpa only [q,PParabolic.FunctionSpaces.Internal.SobolevTruncation.centeredApprox,hz,sub_zero] using
      (PParabolic.FunctionSpaces.Internal.SobolevTruncation.abs_positiveApprox_sub_le (c := 0) (heps j) r)
  let Q : ℕ → PParabolic.Sobolev p ho := fun j => PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p ho (q j ∘ phi)
    ((hq j).comp hphi) (hcphi.comp_left (hq0 j))
  have hP : (P.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => max (phi x) 0 := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae Z,(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p ho phi hphi hcphi).1] with x hx hz
    exact hx.trans (congrArg (fun r : ℝ => max r 0) hz)
  have hQ (j : ℕ) : ((Q j).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (q j ∘ phi) :=
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p ho (q j ∘ phi) ((hq j).comp hphi) (hcphi.comp_left (hq0 j))).1
  have hQt (j : ℕ) : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (Q j) : PParabolic.HilbertVec n → ℝ)
      =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] fun xi => q j (phi xi.toVec) :=
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p ho hb hl (q j ∘ phi) ((hq j).comp hphi) (hcphi.comp_left (hq0 j))
  have hbounds (j : ℕ) : ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      |PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl P xi-max (phi xi.toVec) 0| ≤ 4*eps j := by
    have hlower : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (Q j-((2*eps j) • C)).val.fst x ≤ P.val.fst x := by
      filter_upwards [hP,hQ j,hCv,Lp.coeFn_sub (Q j).val.fst (((2*eps j) • C).val.fst),
        Lp.coeFn_smul (2*eps j) C.val.fst] with x hp hqv hcv hsub hsmul
      change ((Q j).val.fst-((2*eps j) • C).val.fst) x ≤ P.val.fst x
      rw [hsub]
      simp only [Pi.sub_apply]
      change ((2*eps j) • C).val.fst x = (2*eps j)*C.val.fst x at hsmul
      rw [hp,hqv,hsmul,hcv]
      have he := (abs_le.mp (hqerr j (phi x))).2
      change q j (phi x)-2*eps j*1 ≤ max (phi x) 0
      linarith only [he]
    have hupper : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, P.val.fst x ≤ (Q j+((2*eps j) • C)).val.fst x := by
      filter_upwards [hP,hQ j,hCv,Lp.coeFn_add (Q j).val.fst (((2*eps j) • C).val.fst),
        Lp.coeFn_smul (2*eps j) C.val.fst] with x hp hqv hcv hadd hsmul
      change P.val.fst x ≤ ((Q j).val.fst+((2*eps j) • C).val.fst) x
      rw [hadd]
      simp only [Pi.add_apply]
      change ((2*eps j) • C).val.fst x = (2*eps j)*C.val.fst x at hsmul
      rw [hp,hqv,hsmul,hcv]
      have he := (abs_le.mp (hqerr j (phi x))).1
      change max (phi x) 0 ≤ q j (phi x)+2*eps j*1
      linarith only [he]
    have hlw := spatialTrace_mono_ae hn p ho hb hl _ _ hlower
    have hup := spatialTrace_mono_ae hn p ho hb hl _ _ hupper
    rw [map_sub,map_smul] at hlw
    rw [map_add,map_smul] at hup
    filter_upwards [hlw,hup,hQt j,hCt,
      Lp.coeFn_sub (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (Q j)) ((2*eps j) • PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl C),
      Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (Q j)) ((2*eps j) • PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl C),
      Lp.coeFn_smul (2*eps j) (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl C)] with xi hlw hup hqt hct hs ha hm
    rw [hs] at hlw
    rw [ha] at hup
    simp only [Pi.sub_apply,Pi.add_apply] at hlw hup
    rw [hqt,hm] at hlw hup
    simp only [Pi.smul_apply,smul_eq_mul,hct] at hlw hup
    have he := abs_le.mp (hqerr j (phi xi.toVec))
    simp only [mul_one] at hlw hup
    exact abs_le.mpr ⟨by linarith only [hlw,he.1],by linarith only [hup,he.2]⟩
  filter_upwards [ae_all_iff.mpr hbounds] with xi hxi
  have hz : |PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl P xi-max (phi xi.toVec) 0| ≤ 0 :=
    ge_of_tendsto (by simpa only [mul_zero] using hepslim.const_mul 4) (Eventually.of_forall hxi)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

private theorem spatialTrace_positivePartClass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (z : PParabolic.Sobolev p ho) :
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z) = Lp.posPart (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z) := by
  let eps : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have heps (j : ℕ) : 0 < eps j := by dsimp only [eps]; positivity
  have hepslim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose phi hphi hcphi herr _hv _hg using fun j => PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_globalSmoothClass_approx hn p ho hb hl z (heps j)
  let Z : ℕ → PParabolic.Sobolev p ho := fun j => PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p ho (phi j) (hphi j) (hcphi j)
  have hZ : Tendsto Z atTop (𝓝 z) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hepslim
      (fun j => norm_nonneg _) (fun j => (herr j).le)
  have heq (j : ℕ) : PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (Z j)) =
      Lp.posPart (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (Z j)) := by
    apply Lp.ext
    filter_upwards [spatialTrace_positivePart_globalSmooth hn p ho hb hl (phi j) (hphi j) (hcphi j),
      Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (Z j)),
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p ho hb hl (phi j) (hphi j) (hcphi j)] with xi hx hp ht
    rw [hx,hp,ht]
  have hleft := ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl).continuous.comp
    (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass (p := p) (ho := ho))).tendsto z |>.comp hZ
  have hright := (Lp.continuous_posPart.comp (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl).continuous).tendsto z |>.comp hZ
  exact tendsto_nhds_unique hleft (hright.congr fun j => (heq j).symm)

theorem _root_.PParabolic.Equation.Internal.Replacement.spatialTrace_shifted_positivePart {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (z1 z2 : PParabolic.Sobolev p ho) (k : ℝ) :
    ∃ P : PParabolic.Sobolev p ho,
      ((P.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => max (z1.val.fst x-z2.val.fst x-k) 0)) ∧
      ((P.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if k < z1.val.fst x-z2.val.fst x then z1.val.snd x-z2.val.snd x else 0)) ∧
      ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl P : PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D]
        (fun xi => max (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z1 xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z2 xi-k) 0)) ∧
      (P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho ↔
        ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z1 xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z2 xi+k) := by
  obtain ⟨C,hCv,hCg,hCt⟩ := Wiener.Replacement.exists_unit_sobolevClass hn p ho hb hl
  let Z := z1-z2-k • C
  let P := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass Z
  have hZv : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => z1.val.fst x-z2.val.fst x-k := by
    filter_upwards [Lp.coeFn_sub (z1-z2).val.fst (k • C).val.fst,
      Lp.coeFn_sub z1.val.fst z2.val.fst,Lp.coeFn_smul k C.val.fst,hCv] with x hs hd hm hc
    change (z1-z2).val.fst x = z1.val.fst x-z2.val.fst x at hd
    change (k • C).val.fst x = k*C.val.fst x at hm
    change ((z1-z2).val.fst-(k • C).val.fst) x = _
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hd,hm]
    simp only [hc,mul_one]
  have hZg : (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => z1.val.snd x-z2.val.snd x := by
    filter_upwards [Lp.coeFn_sub (z1-z2).val.snd (k • C).val.snd,
      Lp.coeFn_sub z1.val.snd z2.val.snd,Lp.coeFn_smul k C.val.snd,hCg] with x hs hd hm hc
    change (z1-z2).val.snd x = z1.val.snd x-z2.val.snd x at hd
    change (k • C).val.snd x = k • C.val.snd x at hm
    change ((z1-z2).val.snd-(k • C).val.snd) x = _
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hd,hm]
    simp only [hc,smul_zero,sub_zero]
  have hZt : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl Z : PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D]
      fun xi => PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z1 xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z2 xi-k := by
    change (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z1-z2-k • C) : PParabolic.HilbertVec n → ℝ) =ᵐ[_] _
    rw [map_sub,map_sub,map_smul]
    filter_upwards [Lp.coeFn_sub (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z1-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z2)
      (k • PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl C),
      Lp.coeFn_sub (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z1) (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z2),
      Lp.coeFn_smul k (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl C),hCt] with xi hs hd hm hc
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hd,hm]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hc,mul_one]
  have hPt : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl P : PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D]
      fun xi => max (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z1 xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z2 xi-k) 0 := by
    change (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass Z) : PParabolic.HilbertVec n → ℝ) =ᵐ[_] _
    rw [Wiener.Replacement.spatialTrace_positivePartClass hn p ho hb hl Z]
    filter_upwards [Lp.coeFn_posPart (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl Z),hZt] with xi hp hz
    rw [hp,hz]
  refine ⟨P,?_,?_,hPt,?_⟩
  · filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae Z,hZv] with x hp hz
    exact hp.trans (congrArg (fun r : ℝ => max r 0) hz)
  · filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae Z,hZv,hZg] with x hp hz hg
    rw [hp]
    change (if 0 < Z.val.fst x then Z.val.snd x else 0) = _
    rw [hz,hg]
    by_cases hx : k < z1.val.fst x-z2.val.fst x
    · rw [if_pos hx,if_pos (by linarith only [hx])]
    · rw [if_neg hx,if_neg (by linarith only [hx])]
  · rw [← PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker hn p ho hb hl]
    change PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl P = 0 ↔ _
    constructor
    · intro hzero
      filter_upwards [hPt,Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)] with xi hp hz
      rw [hzero,hz] at hp
      simp only [Pi.zero_apply] at hp
      have hh := (le_max_left (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z1 xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl z2 xi-k) 0).trans_eq hp.symm
      linarith only [hh]
    · intro horder
      apply Lp.ext
      filter_upwards [hPt,horder,Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)] with xi hp ho hz
      rw [hp,hz,max_eq_right (by linarith only [ho])]
      rfl

private theorem norm_positivePartClass_le {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (z : PParabolic.Sobolev p ho) : ‖PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z‖ ≤ ‖z‖ := by
  have hv : ‖(PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z).val.fst‖ ≤ ‖z.val.fst‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae z] with x hx
    rw [hx,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  rw [PParabolic.Sobolev.norm_eq,PParabolic.Sobolev.norm_eq]
  exact Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _))
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) hv p.pos.le)
      (Real.rpow_le_rpow (norm_nonneg _) (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_norm_le z) p.pos.le))
    (one_div_pos.mpr p.pos).le

/-- A zero-trace profile minus a nonnegative Sobolev profile has a positive part
represented by a time-Lp Dirichlet profile. -/
theorem _root_.PParabolic.FunctionSpaces.Evolution.exists_dirichlet_positivePart_profile_of_nonneg
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {b T : ℝ}
    (a r : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (ha : MemLp a p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hr : MemLp r p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      a t ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho)
    (hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (r t).val.fst x) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T →
        PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (w t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => max ((a t).val.fst x - (r t).val.fst x) 0 := by
  let P : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho :=
    fun t => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (a t - r t)
  have hsub : MemLp (fun t => a t - r t) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := ha.sub hr
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hsub.of_le_mul (c := 1)
      (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp_aestronglyMeasurable hsub.aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        simpa only [one_mul] using
          Wiener.Replacement.norm_positivePartClass_le p ho (a t - r t))
  have hPLp : MemLp (fun t => (P t).val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Internal.sobolevGraph p ho).subtypeL.comp_memLp' hP
  let g := hPLp.aestronglyMeasurable.mk (fun t => (P t).val)
  have hgeq : (fun t => (P t).val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] g :=
    hPLp.aestronglyMeasurable.ae_eq_mk
  have hvalues : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      g t ∈ PParabolic.FunctionSpaces.zeroTraceGraph p ho := by
    filter_upwards [hgeq, hzero, hnonneg] with t ht hz hnont
    rw [← ht]
    exact PParabolic.Existence.Internal.Replacement.Order.positivePart_sub_mem_zeroTrace
      (r t) (a t) hnont hz
  obtain ⟨w, _hsm, hw, hbudget⟩ :=
    PParabolic.Analysis.Internal.BochnerFoundations.exists_closedSubspace_profile
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (PParabolic.FunctionSpaces.zeroTraceGraph p ho)
      (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceGraph p ho)
      (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
        (hn := hn) (p := p) (ho := ho) (hb := hb))
      g hPLp.aestronglyMeasurable.stronglyMeasurable_mk hvalues
  have hwmem : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (hbudget p.q ENNReal.ofReal_ne_top 1
      (fun z => by
        change ‖z‖ ≤ 1 * ‖z.toClass‖
        simpa only [one_mul] using PParabolic.FunctionSpaces.DirichletSpace.norm_le_norm_toClass z)
      (hPLp.ae_eq hgeq)).1
  refine ⟨w, hwmem, ?_⟩
  filter_upwards [hw, hgeq] with t ht hg
  have heq : (w t).toClass.val = (P t).val := ht.trans hg.symm
  have hval := congrArg (fun z : PParabolic.FunctionSpaces.SobolevLpPair p D => z.fst) heq
  change (w t).scalarLp = (P t).val.fst at hval
  rw [hval]
  filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (a t - r t),
    Lp.coeFn_sub (a t).val.fst (r t).val.fst] with x hp hsub
  rw [hp]
  change max (((a t).val.fst - (r t).val.fst) x) 0 = _
  rw [hsub, Pi.sub_apply]

private theorem exists_ordered_trace_profile_base {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (b T k : ℝ) (z1 z2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hz1 : MemLp z1 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hz2 : MemLp z2 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z1 t) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z2 t) xi+k) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (w t).scalarLp x = max ((z1 t).val.fst x-(z2 t).val.fst x-k) 0 ∧
        (w t).gradientLp x =
          (if k < (z1 t).val.fst x-(z2 t).val.fst x then (z1 t).val.snd x-(z2 t).val.snd x else 0) := by
  obtain ⟨C,hCv,_hCg,_hCt⟩ := exists_unit_sobolevClass hn p ho hb hl
  let Z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => z1 t-z2 t-k • C
  let P : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (Z t)
  have hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (hz1.sub hz2).sub (memLp_const _)
  have hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    hZ.of_le_mul (c := 1) (PParabolic.FunctionSpaces.Internal.Replacement.Order.continuous_positivePartClass.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simpa only [one_mul] using norm_positivePartClass_le p ho (Z t))
  have hPv (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (fun x => (P t).val.fst x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => max ((z1 t).val.fst x-(z2 t).val.fst x-k) 0) := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (Z t),
      Lp.coeFn_sub (z1 t-z2 t).val.fst (k • C).val.fst,
      Lp.coeFn_sub (z1 t).val.fst (z2 t).val.fst,Lp.coeFn_smul k C.val.fst,hCv] with x hp hs hd hm hc
    change (z1 t-z2 t).val.fst x = (z1 t).val.fst x-(z2 t).val.fst x at hd
    change (k • C).val.fst x = k*C.val.fst x at hm
    rw [hp]
    change max (((z1 t-z2 t).val.fst-(k • C).val.fst) x) 0 = _
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hd,hm,hc,mul_one]
  have hfull (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      ((P t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if k < (z1 t).val.fst x-(z2 t).val.fst x then (z1 t).val.snd x-(z2 t).val.snd x else 0) ∧
      ((P t) ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho ↔ ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
        PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z1 t) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z2 t) xi+k) := by
    obtain ⟨Q,hQv,hQg,_hQt,hQzero⟩ := PParabolic.Equation.Internal.Replacement.spatialTrace_shifted_positivePart hn p D ho hb hl (z1 t) (z2 t) k
    have heq : P t = Q := PParabolic.Sobolev.value_injective p ho (Lp.ext ((hPv t).trans hQv.symm))
    rw [heq]
    exact ⟨hQg,hQzero⟩
  have hPLp : MemLp (fun t => (P t).val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (PParabolic.FunctionSpaces.Internal.sobolevGraph p ho).subtypeL.comp_memLp' hP
  let g := hPLp.aestronglyMeasurable.mk (fun t => (P t).val)
  have hgeq : (fun t => (P t).val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] g := hPLp.aestronglyMeasurable.ae_eq_mk
  have hvalues : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, g t ∈ PParabolic.FunctionSpaces.zeroTraceGraph p ho := by
    filter_upwards [hgeq,htrace] with t ht htr
    rw [← ht]
    exact (hfull t).2.mpr htr
  obtain ⟨w,hwm,hw,hbudget⟩ := PParabolic.Analysis.Internal.BochnerFoundations.exists_closedSubspace_profile (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (PParabolic.FunctionSpaces.zeroTraceGraph p ho) (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceGraph p ho)
    (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho) (hb := hb))
    g hPLp.aestronglyMeasurable.stronglyMeasurable_mk hvalues
  have hwmem : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (hbudget p.q ENNReal.ofReal_ne_top 1
    (fun a => by
      change ‖a‖ ≤ 1*‖a.toClass‖
      simpa only [one_mul] using PParabolic.FunctionSpaces.DirichletSpace.norm_le_norm_toClass a)
    (hPLp.ae_eq hgeq)).1
  refine ⟨w,hwmem,?_⟩
  filter_upwards [hw,hgeq] with t ht hgt
  have heq : (w t).toClass.val = (P t).val := ht.trans hgt.symm
  have hval := congrArg (fun a : PParabolic.FunctionSpaces.SobolevLpPair p D => a.fst) heq
  have hgrad := congrArg (fun a : PParabolic.FunctionSpaces.SobolevLpPair p D => a.snd) heq
  change (w t).scalarLp = (P t).val.fst at hval
  change (w t).gradientLp = (P t).val.snd at hgrad
  rw [hval,hgrad]
  filter_upwards [hPv t,(hfull t).1] with x hx hg
  exact ⟨hx,hg⟩

private theorem dirichlet_gradient_zero_on_level {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (u : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (c : ℝ) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u.scalarLp x = c → u.gradientLp x = 0 := by
  let z := PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap u
  have hz := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D ho hb p (PParabolic.FunctionSpaces.Internal.Replacement.Order.classWitness z) {c} (measure_singleton c)
  filter_upwards [hz] with x hx hc
  have h := hx (show PParabolic.FunctionSpaces.Internal.Replacement.Order.classWitness z x ∈ ({c}:Set ℝ) from hc)
  apply PiLp.ext
  intro i
  exact congrFun h i

theorem _root_.PParabolic.Equation.Internal.Replacement.exists_ordered_trace_positivePart_profile {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (b T k : ℝ)
    (z1 z2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hz1 : MemLp z1 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hz2 : MemLp z2 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z1 t) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z2 t) xi+k) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (w t).scalarLp x = max ((z1 t).val.fst x-(z2 t).val.fst x-k) 0 ∧
        (w t).gradientLp x =
          (if k < (z1 t).val.fst x-(z2 t).val.fst x then (z1 t).val.snd x-(z2 t).val.snd x else 0)) ∧
      (∀ eps : ℝ, 0 < eps → ∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          (v t).scalarLp x = min ((w t).scalarLp x) eps ∧
          (v t).gradientLp x =
            (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x < eps then (w t).gradientLp x else 0)) := by
  obtain ⟨w,hw,hchar⟩ := Wiener.Replacement.exists_ordered_trace_profile_base hn p D ho hb hl b T k z1 z2 hz1 hz2 htrace
  refine ⟨w,hw,hchar,?_⟩
  intro eps heps
  obtain ⟨_c,a,_hc,ha,hafull⟩ := PParabolic.FunctionSpaces.DirichletSpace.exists_positivePart_memLp w hw heps.le
  refine ⟨fun t => w t-a t,hw.sub ha,?_⟩
  filter_upwards [hchar] with t ht
  filter_upwards [ht,(hafull t).1,(hafull t).2.1,
    Wiener.Replacement.dirichlet_gradient_zero_on_level hn p ho hb (w t) 0,
    Wiener.Replacement.dirichlet_gradient_zero_on_level hn p ho hb (w t) eps,
    Lp.coeFn_sub (w t).scalarLp (a t).scalarLp,
    Lp.coeFn_sub (w t).gradientLp (a t).gradientLp] with x hx hav hag hz0 hzeps hsubv hsubg
  change ((w t).scalarLp-(a t).scalarLp) x = _ ∧ ((w t).gradientLp-(a t).gradientLp) x = _
  rw [hsubv,hsubg]
  simp only [Pi.sub_apply]
  rw [hav,hag]
  change (w t).scalarLp x-max ((w t).scalarLp x-eps) 0 = min ((w t).scalarLp x) eps ∧
    (w t).gradientLp x-(if eps < (w t).scalarLp x then (w t).gradientLp x else 0) = _
  constructor
  · by_cases h : (w t).scalarLp x ≤ eps
    · rw [max_eq_right (sub_nonpos.mpr h),sub_zero,min_eq_left h]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),min_eq_right (le_of_not_ge h)]
      ring
  · have hnn : 0 ≤ (w t).scalarLp x := hx.1.symm ▸ le_max_right _ _
    by_cases h : 0 < (w t).scalarLp x ∧ (w t).scalarLp x < eps
    · rw [if_pos h,if_neg (not_lt_of_ge h.2.le),sub_zero]
    · rw [if_neg h]
      by_cases habove : eps < (w t).scalarLp x
      · rw [if_pos habove,sub_self]
      · rw [if_neg habove,sub_zero]
        by_cases hz : (w t).scalarLp x = 0
        · exact hz0 hz
        · have hpos : 0 < (w t).scalarLp x := lt_of_le_of_ne hnn (Ne.symm hz)
          have heq : (w t).scalarLp x = eps := le_antisymm (le_of_not_gt habove)
            (le_of_not_gt (fun hlt => h ⟨hpos,hlt⟩))
          exact hzeps heq

theorem _root_.PParabolic.Equation.Internal.Replacement.full_energy_ordered_spatialTrace_shift
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (u1 u2 : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z1 z2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d1 d2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h1 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u1 z1 d1)
    (h2 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u2 z2 d2)
    (he1 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z1 d1)
    (he2 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z2 d2)
    (k : ℝ)
    (htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z1 t) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z2 t) xi+k)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x+k) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u1 t x ≤ u2 t x+k) ∧
      (∫ x, (max (u1 t x-u2 t x-k) 0)^2 ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let hconst : MemLp (fun _ : PParabolic.Space n => k) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const k
  let c : PParabolic.FunctionSpaces.ValueLp D := hconst.toLp (fun _ => k)
  have hc : (c : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => k) := hconst.coeFn_toLp
  obtain ⟨w,hw,hchar,_hclip⟩ := PParabolic.Equation.Internal.Replacement.exists_ordered_trace_positivePart_profile hn p D ho hb hl b T k z1 z2 h1.1 h2.1 htrace
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((u1-u2).interior t-c) := by
    filter_upwards [hchar,h1.2.2.1,h2.2.2.1] with t ht h1t h2t
    apply Lp.ext
    filter_upwards [ht,h1t,h2t,(w t).toValueLp_ae hp,
      Lp.coeFn_posPart ((u1-u2).interior t-c),Lp.coeFn_sub ((u1-u2).interior t) c,
      Lp.coeFn_sub (u1.interior t) (u2.interior t),hc] with x hx hz1 hz2 hwx hpv hs hd hcx
    rw [hwx,hx.1,hpv,hs]
    change max ((z1 t).val.fst x-(z2 t).val.fst x-k) 0 =
      max (((u1.interior t-u2.interior t) x)-c x) 0
    rw [hd,hcx,hz1,hz2]
    rfl
  have hpair : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (d1 t-d2 t) (w t) ≤ 0 := by
    filter_upwards [he1,he2,hchar] with t ht1 ht2 ht
    have hflux : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z1 t).val.snd x)) ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)-
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z2 t).val.snd x)) ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z1 t).val.snd) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (z2 t).val.snd) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [ht] with x hx
      rw [← inner_sub_left,hx.2]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right,Pi.zero_apply]
        exact le_rfl
    have he1t := ht1 (w t)
    have he2t := ht2 (w t)
    simp only [zero_mul,integral_zero] at he1t he2t
    change d1 t (w t)-d2 t (w t) ≤ 0
    linarith only [he1t,he2t,hflux]
  obtain ⟨_hi,henergy⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (u1-u2) c
    (h1.2.1.sub h2.2.1) hw
    (h1.2.2.2.sub hp h2.2.2.2 h1.2.1 h2.2.1) hshared
  have hini : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u1-u2) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) c = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hi,hc,Lp.coeFn_sub (u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt))] with x hx hcx hs
    change (u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)-u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) x ≤ c x
    rw [hs,hcx]
    change u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x-u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ k
    linarith only [hx]
  intro t
  have htE := henergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hini,sub_zero] at htE
  have hI : (∫ tau, (d1 tau-d2 tau) (w tau) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u1-u2) t) c = 0 :=
    le_antisymm (htE.trans_le hI) (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have hle := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hzE
  have horder : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u1 t x ≤ u2 t x+k := by
    filter_upwards [hle,hc,Lp.coeFn_sub (u1 t) (u2 t)] with x hx hcx hs
    change (u1 t-u2 t) x ≤ c x at hx
    rw [hs,hcx] at hx
    change u1 t x-u2 t x ≤ k at hx
    linarith only [hx]
  refine ⟨horder,?_⟩
  calc
    (∫ x, (max (u1 t x-u2 t x-k) 0)^2 ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ _ : PParabolic.Space n, (0:ℝ) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [horder] with x hx
      rw [max_eq_right (by linarith only [hx]),zero_pow (by decide : 2 ≠ 0)]
    _ = 0 := integral_zero _ _

@[expose] def _root_.PParabolic.Equation.Internal.Replacement.parabolicTraceNorm {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ)
    (f1 f2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) (a1 a2 : PParabolic.FunctionSpaces.ValueLp D) : ℝ≥0∞ :=
  max (essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => eLpNorm (fun xi : PParabolic.HilbertVec n =>
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f1 t) xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f2 t) xi)
      ⊤ (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (eLpNorm (fun x => a1 x-a2 x) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D))

private theorem eLpNorm_top_le_ofReal_iff {X : Type*} [MeasurableSpace X] (mu : Measure X) (f : X → ℝ)
    (hf : AEStronglyMeasurable f mu) (k : ℝ) (hk : 0 ≤ k) :
    eLpNorm f ⊤ mu ≤ ENNReal.ofReal k ↔ ∀ᵐ x ∂mu, |f x| ≤ k := by
  constructor
  · intro hbnd
    rw [eLpNorm_exponent_top hf] at hbnd
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := mu)] with x hx
    have hx' : ENNReal.ofReal |f x| ≤ eLpNormEssSup f mu := by
      simpa only [Real.enorm_eq_ofReal_abs] using hx
    exact (ENNReal.ofReal_le_ofReal_iff hk).mp (hx'.trans hbnd)
  · intro hbnd
    rw [eLpNorm_exponent_top hf]
    exact eLpNormEssSup_le_of_ae_bound (by simpa only [Real.norm_eq_abs] using hbnd)

theorem _root_.PParabolic.Equation.Internal.Replacement.parabolicTraceNorm_eq_sInf_bounds {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ)
    (f1 f2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hf1 : MemLp f1 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hf2 : MemLp f2 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (a1 a2 : PParabolic.FunctionSpaces.ValueLp D) :
    PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl b T f1 f2 a1 a2 =
      sInf {r : ℝ≥0∞ | ∃ k : ℝ, 0 ≤ k ∧ r = ENNReal.ofReal k ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
          |PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f1 t) xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f2 t) xi| ≤ k) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |a1 x-a2 x| ≤ k)} := by
  have _ := hf1
  have _ := hf2
  let tr := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl
  have htraceMeas (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      AEStronglyMeasurable (fun xi => tr (f1 t) xi - tr (f2 t) xi)
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) :=
    (Lp.aestronglyMeasurable (tr (f1 t))).sub (Lp.aestronglyMeasurable (tr (f2 t)))
  have hinitMeas := (Lp.aestronglyMeasurable a1).sub (Lp.aestronglyMeasurable a2)
  let B := PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl b T f1 f2 a1 a2
  have hbound (k : ℝ) (hk : 0 ≤ k) : B ≤ ENNReal.ofReal k ↔
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
        |PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f1 t) xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f2 t) xi| ≤ k) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |a1 x-a2 x| ≤ k) := by
    constructor
    · intro h
      have ht : essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => eLpNorm (fun xi : PParabolic.HilbertVec n =>
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f1 t) xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f2 t) xi)
          ⊤ (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal k :=
        (le_max_left _ _).trans h
      have hi : eLpNorm (fun x => a1 x-a2 x) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal k :=
        (le_max_right _ _).trans h
      constructor
      · filter_upwards [ae_le_essSup (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
          (f := fun t => eLpNorm (fun xi : PParabolic.HilbertVec n => PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f1 t) xi-
            PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f2 t) xi) ⊤ (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D))] with t hx
        exact (Wiener.Replacement.eLpNorm_top_le_ofReal_iff (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) (fun xi : PParabolic.HilbertVec n =>
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f1 t) xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f2 t) xi) (htraceMeas t) k hk).mp (hx.trans ht)
      · exact (Wiener.Replacement.eLpNorm_top_le_ofReal_iff (PParabolic.FunctionSpaces.spatialMeasure D) (fun x => a1 x-a2 x) hinitMeas k hk).mp hi
    · rintro ⟨ht,hi⟩
      have hti : essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => eLpNorm (fun xi : PParabolic.HilbertVec n =>
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f1 t) xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f2 t) xi)
          ⊤ (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ENNReal.ofReal k := by
        exact essSup_le_of_ae_le _ (ht.mono fun t hx =>
          (Wiener.Replacement.eLpNorm_top_le_ofReal_iff (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) (fun xi : PParabolic.HilbertVec n =>
            PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f1 t) xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f2 t) xi) (htraceMeas t) k hk).mpr hx)
      have hii : eLpNorm (fun x => a1 x-a2 x) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal k :=
        (Wiener.Replacement.eLpNorm_top_le_ofReal_iff (PParabolic.FunctionSpaces.spatialMeasure D) (fun x => a1 x-a2 x) hinitMeas k hk).mpr hi
      exact max_le hti hii
  apply le_antisymm
  · apply le_sInf
    rintro r ⟨k,hk,rfl,ht,hi⟩
    exact (hbound k hk).mpr ⟨ht,hi⟩
  · by_cases hB : B = ⊤
    · change sInf _ ≤ B
      rw [hB]
      exact le_top
    · have hBB : B ≤ ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).ge
      have hbnd := (hbound B.toReal ENNReal.toReal_nonneg).mp hBB
      apply le_trans ?_ (ENNReal.ofReal_toReal hB).le
      apply sInf_le
      exact ⟨B.toReal,ENNReal.toReal_nonneg,rfl,hbnd.1,hbnd.2⟩

private theorem essSup_section_eLpNorm_top {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (mu : Measure X) (nu : Measure Y)
    [SFinite mu] [SFinite nu] (f : X × Y → ℝ) (hf : AEStronglyMeasurable f (mu.prod nu)) :
    essSup (fun t => eLpNorm (fun x => f (x,t)) ⊤ mu) nu = eLpNorm f ⊤ (mu.prod nu) := by
  let g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[mu.prod nu] g := hf.ae_eq_mk
  have hfgsec : ∀ᵐ t ∂nu, ∀ᵐ x ∂mu, f (x,t) = g (x,t) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := nu) (ν := mu)).quasiMeasurePreserving.ae hfg)
  have hleft : essSup (fun t => eLpNorm (fun x => f (x,t)) ⊤ mu) nu =
      essSup (fun t => eLpNorm (fun x => g (x,t)) ⊤ mu) nu :=
    essSup_congr_ae (hfgsec.mono fun t ht => eLpNorm_congr_ae ht)
  rw [hleft,eLpNorm_congr_ae hfg]
  have hgsec (t : Y) : AEStronglyMeasurable (fun x => g (x,t)) mu :=
    (hg.comp_measurable measurable_prodMk_right).aestronglyMeasurable
  apply le_antisymm
  · have hb : ∀ᵐ y ∂mu.prod nu, ‖g y‖ₑ ≤ eLpNorm g ⊤ (mu.prod nu) := by
      simpa only [eLpNorm_exponent_top hg.aestronglyMeasurable] using (ae_le_eLpNormEssSup (f := g) (μ := mu.prod nu))
    have hs := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := nu) (ν := mu)).quasiMeasurePreserving.ae hb)
    exact essSup_le_of_ae_le _ (hs.mono fun t ht => by
      change eLpNorm (fun x => g (x,t)) ⊤ mu ≤ _
      rw [eLpNorm_exponent_top (hgsec t)]
      exact eLpNormEssSup_le_of_ae_enorm_bound ht)
  · let C := essSup (fun t => eLpNorm (fun x => g (x,t)) ⊤ mu) nu
    have hs : ∀ᵐ t ∂nu, ∀ᵐ x ∂mu, ‖g (x,t)‖ₑ ≤ C := by
      filter_upwards [ae_le_essSup (μ := nu) (f := fun t => eLpNorm (fun x => g (x,t)) ⊤ mu)] with t ht
      filter_upwards [ae_le_eLpNormEssSup (f := fun x => g (x,t)) (μ := mu)] with x hx
      exact hx.trans ((eLpNormEssSup_le_eLpNorm_top).trans ht)
    have hm : MeasurableSet {y : Y × X | ‖g (y.2,y.1)‖ₑ ≤ C} :=
      measurableSet_le (hg.measurable.comp measurable_swap).enorm measurable_const
    have hp : ∀ᵐ y ∂nu.prod mu, ‖g (y.2,y.1)‖ₑ ≤ C := (Measure.ae_prod_iff_ae_ae hm).mpr hs
    have hp' : ∀ᵐ y ∂mu.prod nu, ‖g y‖ₑ ≤ C :=
      (Measure.measurePreserving_swap (μ := mu) (ν := nu)).quasiMeasurePreserving.ae hp
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound hp'

private theorem parabolicTraceNorm_joint_data {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (b T : ℝ)
    (f1 f2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hf1 : MemLp f1 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hf2 : MemLp f2 p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (a1 a2 : PParabolic.FunctionSpaces.ValueLp D) (B1 B2 : PParabolic.HilbertVec n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hB1 : AEStronglyMeasurable B1 ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hB2 : AEStronglyMeasurable B2 ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f1 t) xi = B1 (xi,t) ∧
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f2 t) xi = B2 (xi,t)) :
    PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl b T f1 f2 a1 a2 =
      max (eLpNorm (fun y => B1 y-B2 y) ⊤ ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
        (eLpNorm (fun x => a1 x-a2 x) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D)) := by
  have _ := hf1
  have _ := hf2
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) := ⟨by
    change (Measure.hausdorffMeasure ((n:ℝ)-1)).restrict (PParabolic.HilbertVec.ofVec '' frontier D) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact PParabolic.FunctionSpaces.Internal.BoundaryTrace.hausdorffMeasure_frontier_lt_top hn ho hb hl⟩
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => eLpNorm (fun xi : PParabolic.HilbertVec n =>
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f1 t) xi-PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (f2 t) xi)
      ⊤ (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => eLpNorm (fun xi => B1 (xi,t)-B2 (xi,t)) ⊤ (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) := by
    filter_upwards [hrep] with t ht
    apply eLpNorm_congr_ae
    filter_upwards [ht] with xi hx
    rw [hx.1,hx.2]
  unfold PParabolic.Equation.Internal.Replacement.parabolicTraceNorm
  rw [essSup_congr_ae heq]
  rw [essSup_section_eLpNorm_top (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => B1 y-B2 y) (hB1.sub hB2)]

/-- The norm bound holds on every closed time slice. -/
private theorem full_energy_boundary_norm_closed_slices
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (u1 u2 : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z1 z2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d1 d2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h1 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u1 z1 d1)
    (h2 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u2 z2 d2)
    (he1 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z1 d1)
    (he2 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z2 d2) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, eLpNorm (fun x => u1 t x-u2 t x) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤
      PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl b T z1 z2
        (u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) := by
  intro t
  rw [PParabolic.Equation.Internal.Replacement.parabolicTraceNorm_eq_sInf_bounds hn p D ho hb hl b T z1 z2 h1.1 h2.1]
  apply le_sInf
  rintro r ⟨k,hk,rfl,htrace,hi⟩
  apply (eLpNorm_top_le_ofReal_iff (PParabolic.FunctionSpaces.spatialMeasure D) _
    ((Lp.aestronglyMeasurable (u1 t)).sub (Lp.aestronglyMeasurable (u2 t))) k hk).mpr
  have htr12 : ∀ᵐ tau ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z1 tau) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z2 tau) xi+k := by
    filter_upwards [htrace] with tau ht
    filter_upwards [ht] with xi hx
    have hh := (abs_le.mp hx).2
    linarith only [hh]
  have htr21 : ∀ᵐ tau ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z2 tau) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (z1 tau) xi+k := by
    filter_upwards [htrace] with tau ht
    filter_upwards [ht] with xi hx
    have hh := (abs_le.mp hx).1
    linarith only [hh]
  have hi12 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x+k := by
    filter_upwards [hi] with x hx
    have hh := (abs_le.mp hx).2
    linarith only [hh]
  have hi21 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x+k := by
    filter_upwards [hi] with x hx
    have hh := (abs_le.mp hx).1
    linarith only [hh]
  have h12 := (PParabolic.Equation.Internal.Replacement.full_energy_ordered_spatialTrace_shift hn p D ho hb hl hp b T hbt
    u1 u2 z1 z2 d1 d2 h1 h2 he1 he2 k htr12 hi12 t).1
  have h21 := (PParabolic.Equation.Internal.Replacement.full_energy_ordered_spatialTrace_shift hn p D ho hb hl hp b T hbt
    u2 u1 z2 z1 d2 d1 h2 h1 he2 he1 k htr21 hi21 t).1
  filter_upwards [h12,h21] with x hx hy
  change u1 t x ≤ u2 t x + k at hx
  change u2 t x ≤ u1 t x + k at hy
  change |u1 t x - u2 t x| ≤ k
  exact abs_le.mpr ⟨by linarith only [hy],by linarith only [hx]⟩

/-- Genuine joint classes satisfy the source product estimate. This bound does
not identify them product-a.e. with literal Lp evaluation. -/
private theorem exists_boundary_norm_joint_classes
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (u1 u2 : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z1 z2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d1 d2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h1 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u1 z1 d1)
    (h2 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u2 z2 d2)
    (he1 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z1 d1)
    (he2 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z2 d2) :
    ∃ U1 U2 : Lp ℝ p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T),
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U1 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u1.interior t ∧
        (fun x => U2 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u2.interior t) ∧
      eLpNorm (fun y => U1 y-U2 y) ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
        PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl b T z1 z2
          (u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨U1,_G1,hU1⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.exists_full_joint_value_gradient hb z1 h1.1
  obtain ⟨U2,_G2,hU2⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.exists_full_joint_value_gradient hb z2 h2.1
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U1 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u1.interior t ∧
      (fun x => U2 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u2.interior t := by
    filter_upwards [hU1,hU2,h1.2.2.1,h2.2.2.1] with t h1t h2t hz1 hz2
    exact ⟨h1t.1.trans hz1,h2t.1.trans hz2⟩
  refine ⟨U1,U2,hshare,?_⟩
  change eLpNorm (fun y => U1 y-U2 y) ⊤ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ≤ _
  rw [← essSup_section_eLpNorm_top (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => U1 y-U2 y) ((Lp.aestronglyMeasurable U1).sub (Lp.aestronglyMeasurable U2))]
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, eLpNorm (fun x => U1 (x,t)-U2 (x,t)) ⊤
      (PParabolic.FunctionSpaces.spatialMeasure D) ≤ PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl b T z1 z2
        (u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) := by
    filter_upwards [hshare] with t ht
    have heq : (fun x => U1 (x,t)-U2 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => u1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x-u2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) := ht.1.sub ht.2
    rw [eLpNorm_congr_ae heq]
    exact full_energy_boundary_norm_closed_slices hn p D ho hb hl hp b T hbt
      u1 u2 z1 z2 d1 d2 h1 h2 he1 he2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact essSup_le_of_ae_le _ hbound

theorem _root_.PParabolic.Equation.Internal.Replacement.exists_full_energy_joint_representatives
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d) :
    ∃ (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
      StronglyMeasurable U ∧ StronglyMeasurable G ∧
      MemLp U p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U (x,t)) (fun x i => G (x,t) i))  := by
  obtain ⟨U,G,hU,hG,hrep,hmom⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_fullSobolev_joint_representatives p ho b T z h.1.aestronglyMeasurable
  have hmem := (hmom p.q ENNReal.ofReal_ne_top h.1).2.2 rfl
  refine ⟨U,G,hU,hG,hmem.1,hmem.2.1,?_⟩
  filter_upwards [hrep,h.2.2.1] with t ht hshared
  exact ⟨ht.1.symm.trans hshared,ht.1.symm,ht.2.1.symm,ht.2.2⟩

theorem _root_.PParabolic.Equation.Internal.Replacement.full_energy_boundary_norm_contraction
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (u1 u2 : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z1 z2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d1 d2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h1 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u1 z1 d1)
    (h2 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u2 z2 d2)
    (he1 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z1 d1)
    (he2 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z2 d2) :
    let B := PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl b T z1 z2
      (u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, eLpNorm (fun x => u1 t x-u2 t x) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤ B) ∧
    (∀ (U1 U2 : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      AEStronglyMeasurable U1 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      AEStronglyMeasurable U2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        U1 (x,t) = u1.interior t x ∧ U2 (x,t) = u2.interior t x) →
      eLpNorm (fun y => U1 y-U2 y) ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ B)  := by
  dsimp only
  have hslices := Wiener.Replacement.full_energy_boundary_norm_closed_slices hn p D ho hb hl hp b T hbt
    u1 u2 z1 z2 d1 d2 h1 h2 he1 he2
  refine ⟨hslices,?_⟩
  intro U1 U2 hU1 hU2 hrep
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  change eLpNorm (fun y => U1 y-U2 y) ⊤ ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ≤ _
  rw [← Wiener.Replacement.essSup_section_eLpNorm_top (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => U1 y-U2 y) (hU1.sub hU2)]
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, eLpNorm (fun x => U1 (x,t)-U2 (x,t)) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤
      PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl b T z1 z2 (u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) := by
    filter_upwards [hrep] with t ht
    have heq : (fun x => U1 (x,t)-U2 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => u1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x-u2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) := by
      filter_upwards [ht] with x hx
      exact congrArg₂ (fun a b : ℝ => a-b) hx.1 hx.2
    rw [eLpNorm_congr_ae heq]
    exact hslices (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  exact essSup_le_of_ae_le _ hbound

/-- The same original energy data produce the actual joint fields and both norm bounds. -/
theorem _root_.PParabolic.Equation.Internal.Replacement.full_energy_boundary_norm_contraction_with_representatives
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (u1 u2 : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z1 z2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d1 d2 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h1 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u1 z1 d1)
    (h2 : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u2 z2 d2)
    (he1 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z1 d1)
    (he2 : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z2 d2) :
    let B := PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl b T z1 z2
      (u1 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, eLpNorm (fun x => u1 t x-u2 t x) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤ B) ∧
    ∃ (U1 U2 : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (G1 G2 : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n),
      StronglyMeasurable U1 ∧ StronglyMeasurable U2 ∧
      StronglyMeasurable G1 ∧ StronglyMeasurable G2 ∧
      MemLp U1 p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ MemLp U2 p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      MemLp G1 p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧ MemLp G2 p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((fun x => U1 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u1.interior t : PParabolic.Space n → ℝ)) ∧
        ((fun x => U2 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u2.interior t : PParabolic.Space n → ℝ)) ∧
        ((fun x => U1 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z1 t).val.fst : PParabolic.Space n → ℝ)) ∧
        ((fun x => U2 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z2 t).val.fst : PParabolic.Space n → ℝ)) ∧
        ((fun x => G1 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z1 t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
        ((fun x => G2 (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z2 t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U1 (x,t)) (fun x i => G1 (x,t) i) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => U2 (x,t)) (fun x i => G2 (x,t) i)) ∧
      eLpNorm (fun y => U1 y-U2 y) ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ B := by
  dsimp only
  have hroot := PParabolic.Equation.Internal.Replacement.full_energy_boundary_norm_contraction hn p D ho hb hl hp b T hbt
    u1 u2 z1 z2 d1 d2 h1 h2 he1 he2
  refine ⟨hroot.1,?_⟩
  obtain ⟨U1,G1,hU1,hG1,hU1p,hG1p,hrep1⟩ :=
    PParabolic.Equation.Internal.Replacement.exists_full_energy_joint_representatives hn p D ho hb hp b T u1 z1 d1 h1
  obtain ⟨U2,G2,hU2,hG2,hU2p,hG2p,hrep2⟩ :=
    PParabolic.Equation.Internal.Replacement.exists_full_energy_joint_representatives hn p D ho hb hp b T u2 z2 d2 h2
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      U1 (x,t)=u1.interior t x ∧ U2 (x,t)=u2.interior t x := by
    filter_upwards [hrep1,hrep2] with t ht1 ht2
    exact ht1.1.and ht2.1
  refine ⟨U1,U2,G1,G2,hU1,hU2,hG1,hG2,hU1p,hU2p,hG1p,hG2p,?_,
    hroot.2 U1 U2 hU1.aestronglyMeasurable hU2.aestronglyMeasurable hsections⟩
  filter_upwards [hrep1,hrep2] with t ht1 ht2
  exact ⟨ht1.1,ht2.1,ht1.2.1,ht2.2.1,ht1.2.2.1,ht2.2.2.1,ht1.2.2.2,ht2.2.2.2⟩

end Wiener.Replacement
