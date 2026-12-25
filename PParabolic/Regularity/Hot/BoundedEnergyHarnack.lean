/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStepComposition
public import PParabolic.Regularity.Degenerate.InitialTraceQuarterExpansion
public import PParabolic.Regularity.Degenerate.PersistenceRightTrace
import PParabolic.Regularity.Degenerate.TraceQuarterProofSteps
import PParabolic.Regularity.Hot.NormalizedReceiver
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Hot
end Wiener.LocalEnergy.Hot

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Hot

section
open Wiener.Evolution Scaling

private theorem source_energy_raw_dual {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (A : Set (PParabolic.Space n)) (s T : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp A s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : IsCompact (closure D)) (hDA : closure D ⊆ A)
    (a b : ℝ) (hsa : s < a) (hab : a < b) (hbT : b < T) :
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨P,z,d,he,hraw⟩ := hu D ho hb hc hDA a b hsa hab hbT
  refine ⟨d,he.2.1,?_⟩
  intro v φ hφ hcφ hsφ
  have hid := he.2.2.2 v φ hφ hcφ hsφ
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, inner ℝ (P.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v)*
        deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      apply integral_congr_ae
      filter_upwards [hraw] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht.1,PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp v] with x hx hv
      rw [hx,hv]
      exact mul_comm _ _
    _ = _ := hid

private theorem harnack_clock_product (p R K S : ℝ) (hR : 0 < R) (hK : 0 < K) :
    (K^(2-p)*R^p)*(K^(p-2)*S/R^p) = S := by
  have hpow : K^(2-p)*K^(p-2) = 1 := by
    rw [← Real.rpow_add hK]
    norm_num
  have hrp := (Real.rpow_pos_of_pos hR p).ne'
  field_simp
  rw [hpow,one_mul]

private theorem harnack_waiting_time_identity (p H R M Mc : ℝ)
    (hM : 0 < M) (hMc : 0 < Mc) :
    (H*Mc^(p-2))*R^p*M^(2-p) = H*R^p*(M/Mc)^(2-p) := by
  rw [Real.div_rpow hM.le hMc.le]
  rw [show 2-p = -(p-2) by ring, Real.rpow_neg hMc.le,
    Real.rpow_neg hM.le, div_inv_eq_mul]
  ring

private theorem harnack_short_horizon_bound (p H R M Mc S : ℝ)
    (hp : 2 < p) (hH : 0 < H) (hR : 0 < R) (hM : 0 < M)
    (hMc : 0 < Mc) (hS : 0 < S)
    (hL : (M/Mc)^(p-2)*S/R^p < H) :
    M < ((H*Mc^(p-2))*R^p/S)^(1/(p-2)) := by
  have hb : 0 < p-2 := sub_pos.mpr hp
  have hRp := Real.rpow_pos_of_pos hR p
  have hMp := Real.rpow_pos_of_pos hMc (p-2)
  have hbase : 0 < (H*Mc^(p-2))*R^p/S :=
    div_pos (mul_pos (mul_pos hH hMp) hRp) hS
  have hpower : M^(p-2) < (H*Mc^(p-2))*R^p/S := by
    have h := (div_lt_iff₀ hRp).mp hL
    rw [Real.div_rpow hM.le hMc.le,div_mul_eq_mul_div] at h
    have h' := (div_lt_iff₀ hMp).mp h
    apply (lt_div_iff₀ hS).mpr
    convert h' using 1
    ring
  apply (Real.rpow_lt_rpow_iff hM.le (Real.rpow_nonneg hbase.le _) hb).mp
  rw [← Real.rpow_mul hbase.le]
  simpa only [one_div,inv_mul_cancel₀ hb.ne',Real.rpow_one] using hpower

private theorem harnack_average_normalized {n : ℕ} (x0 : PParabolic.Space n)
    (R M Mc : ℝ) (hR : 0 < R) (hM : 0 < M) (hMc : 0 < Mc)
    (f : PParabolic.Space n → ℝ)
    (havg : M = (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹*∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x) :
    (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
      (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, (M/Mc)⁻¹*f (x0+R • x)) = Mc := by
  have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.spatial_average_affine_mul x0 hR 1 (M/Mc)⁻¹ f
  have he : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1 = PParabolic.euclideanBall 1 := by
    ext x
    simp only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,PParabolic.euclideanBall,sub_zero,mem_ofPred_eq]
  rw [he]
  change _ = Mc
  rw [show (fun x => (M/Mc)⁻¹*f (x0+R • x)) =
    (fun x => (M/Mc)⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) from rfl, hi]
  have hball : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*1) = PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R := by
    simp only [PParabolic.FunctionSpaces.quantitativePhysicalBall,PParabolic.Regularity.LocalEnergy.Hot.spatialBall,mul_one]
  rw [hball,← havg]
  field_simp

private theorem continuousOn_ennreal_le_of_ae_le (U : Set ℝ) (hU : IsOpen U)
    (f : ℝ → ℝ≥0∞) (hf : ContinuousOn f U) (c : ℝ≥0∞)
    (hae : ∀ᵐ x ∂volume.restrict U, f x ≤ c) : ∀ x ∈ U, f x ≤ c := by
  intro x hx
  by_contra hbad
  have hlt : c < f x := lt_of_not_ge hbad
  have hn : {y | c < f y} ∈ 𝓝 x :=
    (hf.continuousAt (hU.mem_nhds hx)).eventually (Ioi_mem_nhds hlt)
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) hn)
  have hglobal : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ U → f y ≤ c :=
    (ae_restrict_iff' hU.measurableSet).mp hae
  have hnull : volume V = 0 := by
    apply measure_mono_null (t := {y | ¬(y ∈ U → f y ≤ c)}) ?_
      (mem_ae_iff.mp hglobal)
    intro y hy hgood
    exact (not_le_of_gt (hV hy).2) (hgood (hV hy).1)
  exact (ne_of_gt (hVo.measure_pos volume ⟨x,hxV⟩)) hnull

private theorem strong_initial_limit_of_essential (s T : ℝ)
    (f : ℝ → ℝ≥0∞) (hf : ContinuousOn f (Ioo s T))
    (hlim : Tendsto f (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s T) (𝓝 0)) :
    Tendsto f (𝓝[Ioo s T] s) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have he := ENNReal.tendsto_nhds_zero.mp hlim ε hε
  change ∀ᶠ t in 𝓝[Ioo s T] s ⊓ ae volume, f t ≤ ε at he
  obtain ⟨A,hA,B,hB,hsmall⟩ := Filter.eventually_inf.mp he
  obtain ⟨V,hV,hVA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hA
  obtain ⟨d,hd,hdV⟩ := Metric.mem_nhds_iff.mp hV
  let J := Ioo s T ∩ Metric.ball s d
  have hJ : IsOpen J := isOpen_Ioo.inter Metric.isOpen_ball
  have hsmallJ : ∀ᵐ t ∂volume.restrict J, f t ≤ ε := by
    filter_upwards [ae_restrict_of_ae hB,ae_restrict_mem hJ.measurableSet] with t ht htJ
    exact hsmall t ⟨hVA ⟨hdV htJ.2,htJ.1⟩,ht⟩
  have hall := continuousOn_ennreal_le_of_ae_le J hJ f (hf.mono inter_subset_left) ε hsmallJ
  filter_upwards [self_mem_nhdsWithin,mem_of_superset
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds s hd)) (fun _ h => h)] with t ht htd
  exact hall t ⟨ht,htd⟩

private theorem continuousOn_l2_distance {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s T : ℝ) (u : α × ℝ → ℝ) (u0 : α → ℝ)
    (hm : ∀ t ∈ Ioo s T, MemLp (fun x => u (x,t)) 2 μ)
    (h0 : MemLp u0 2 μ)
    (ht : ∀ t ∈ Ioo s T, Tendsto
      (fun a => eLpNorm (fun x => u (x,a)-u (x,t)) 2 μ)
      (𝓝[Ioo s T] t) (𝓝 0)) :
    ContinuousOn (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2 μ) (Ioo s T) := by
  let P : Ioo s T → Lp ℝ 2 μ := fun t => (hm t.val t.property).toLp (fun x => u (x,t.val))
  let P0 := h0.toLp u0
  have hP : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun a : Ioo s T => fun x => u (x,a.val))
      (fun a => hm a.val a.property) (fun x => u (x,t.val)) (hm t.val t.property)).mpr
    exact (ht t.val t.property).comp (tendsto_nhdsWithin_iff.mpr
      ⟨continuous_subtype_val.continuousAt,Eventually.of_forall (fun a => a.property)⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  have heq (t : Ioo s T) : eLpNorm (fun x => u (x,t.val)-u0 x) 2 μ = ‖P t-P0‖ₑ := by
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (P t) P0,(hm t.val t.property).coeFn_toLp,h0.coeFn_toLp]
      with x hsub hx hzero
    change u (x,t.val)-u0 x = (P t-P0) x
    rw [hsub]
    change u (x,t.val)-u0 x = P t x-P0 x
    change P t x = u (x,t.val) at hx
    change P0 x = u0 x at hzero
    rw [hx,hzero]
  convert continuous_enorm.comp (hP.sub continuous_const) using 1
  funext t
  exact heq t

private theorem affine_l2_difference_tendsto {n : ℕ} {l : Filter ℝ}
    (x0 : PParabolic.Space n) (t0 : ℝ) {R τ : ℝ} (hR : 0 < R) (K : ℝ)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n → ℝ)
    (ht : Tendsto (fun a => eLpNorm (fun x => u (x,t0+τ*a)-f x) 2
      (volume.restrict D)) l (𝓝 0)) :
    Tendsto (fun a => eLpNorm
      (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,a)-K⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) 2
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D))) l (𝓝 0) := by
  let B : ℝ≥0∞ := ENNReal.ofReal ((R^n)⁻¹)^(1/(2:ℝ≥0∞).toReal)
  have hB : B ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg
    (by norm_num : (0:ℝ) ≤ 1/(2:ℝ≥0∞).toReal) ENNReal.ofReal_ne_top
  have heq (a : ℝ) :
      eLpNorm (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,a)-K⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) 2
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) =
      ‖K⁻¹‖ₑ*(B*eLpNorm (fun x => u (x,t0+τ*a)-f x) 2 (volume.restrict D)) := by
    have hfun : (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,a)-K⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) =
        K⁻¹ • ((fun x => u (x,t0+τ*a)-f x) ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) := by
      funext x
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,Pi.smul_apply,smul_eq_mul,Function.comp_apply,mul_sub]
    rw [hfun,eLpNorm_const_smul,PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace x0 hR]
  have h₁ := ENNReal.Tendsto.const_mul ht
    (Or.inr hB : (0:ℝ≥0∞) ≠ 0 ∨ B ≠ ∞)
  have h₂ := ENNReal.Tendsto.const_mul h₁
    (Or.inr enorm_ne_top : B*(0:ℝ≥0∞) ≠ 0 ∨ ‖K⁻¹‖ₑ ≠ ∞)
  simpa only [heq,Function.comp_apply,mul_zero] using h₂

private theorem patched_affine_l2_slices {n : ℕ}
    (x0 : PParabolic.Space n) (s T t0 R τ K L : ℝ)
    (hR : 0 < R) (hτ : 0 < τ) (hL : 0 < L)
    (ht0 : t0 ∈ Ico s T) (hend : t0+τ*L = T)
    (u : PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n → ℝ)
    (hslice : ∀ r : ℝ, 0 < r → r < 8*R → ∀ t ∈ Ioo s T,
      MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun a => eLpNorm (fun x => u (x,a)-u (x,t)) 2
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo s T] t) (𝓝 0))
    (htrace : ∀ r : ℝ, 0 < r → r < 8*R →
      MemLp f 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun a => eLpNorm (fun x => u (x,a)-f x) 2
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t0 T] t0) (𝓝 0)) :
    let v := fun z : PParabolic.Space n × ℝ => if z.2=0 then K⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z.1)
      else PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u z
    ∀ r : ℝ, 0 < r → r < 8 → ∀ t ∈ Ico 0 L,
      MemLp (fun x => v (x,t)) 2 (volume.restrict (PParabolic.euclideanBall r)) ∧
      Tendsto (fun a => eLpNorm (fun x => v (x,a)-v (x,t)) 2
        (volume.restrict (PParabolic.euclideanBall r))) (𝓝[Ico 0 L] t) (𝓝 0) := by
  dsimp only
  let v := fun z : PParabolic.Space n × ℝ => if z.2=0 then K⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z.1)
    else PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u z
  intro r hr hr8 t ht
  have hRr : 0 < R*r := mul_pos hR hr
  have hRr8 : R*r < 8*R := by nlinarith only [hR,hr8]
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r)
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D = PParabolic.euclideanBall r := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR r
  have hgeom : D = PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (R*r) := rfl
  obtain ⟨hm0,htr0⟩ := htrace (R*r) hRr hRr8
  rw [← hgeom] at hm0 htr0
  have hm0' := ((PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff x0 hR D f 2).mpr hm0).const_smul K⁻¹
  rw [hpre] at hm0'
  have hmap (a : ℝ) (ha : a ∈ Ioo 0 L) : t0+τ*a ∈ Ioo s T :=
    ⟨lt_of_le_of_lt ht0.1 (lt_add_of_pos_right t0 (mul_pos hτ ha.1)),
      by rw [← hend];exact add_lt_add_right (mul_lt_mul_of_pos_left ha.2 hτ) t0⟩
  by_cases htzero : t=0
  · subst t
    refine ⟨?_,?_⟩
    · change MemLp (fun x => K⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) 2 (volume.restrict (PParabolic.euclideanBall r)) at hm0'
      simpa only [if_pos rfl,if_true] using hm0'
    · have hset : Ico (0:ℝ) L = insert 0 (Ioo 0 L) := by
        ext a
        simp only [mem_Ico,mem_insert_iff,mem_Ioo]
        constructor
        · rintro ⟨ha,haL⟩
          rcases ha.eq_or_lt with hh | hh
          · exact Or.inl hh.symm
          · exact Or.inr ⟨hh,haL⟩
        · rintro (rfl | ⟨ha,haL⟩)
          · exact ⟨le_rfl,hL⟩
          · exact ⟨ha.le,haL⟩
      rw [hset,nhdsWithin_insert]
      apply Filter.Tendsto.sup
      · apply tendsto_pure_left.mpr
        intro V hV
        simp only [sub_self]
        change eLpNorm (0 : PParabolic.Space n → ℝ) 2 (volume.restrict (PParabolic.euclideanBall r)) ∈ V
        rw [eLpNorm_zero]
        exact mem_of_mem_nhds hV
      · have htime : Tendsto (fun a : ℝ => t0+τ*a) (𝓝[Ioo (0:ℝ) L] 0)
            (𝓝[Ioo t0 T] t0) := by
          have hc : Continuous (fun a : ℝ => t0+τ*a) := by fun_prop
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨?_,?_⟩
          · simpa only [mul_zero,add_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with a ha
            have hm := hmap a ha
            exact ⟨lt_add_of_pos_right t0 (mul_pos hτ ha.1),hm.2⟩
        have hh := affine_l2_difference_tendsto x0 t0 hR K D u f (htr0.comp htime)
        rw [hpre] at hh
        apply hh.congr'
        filter_upwards [self_mem_nhdsWithin] with a ha
        congr 1
        funext x
        simp only [if_neg ha.1.ne',if_true]
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htzero)
    have htphys := hmap t ⟨htpos,ht.2⟩
    obtain ⟨hm,hl⟩ := hslice (R*r) hRr hRr8 (t0+τ*t) htphys
    rw [← hgeom] at hm hl
    have hm' := ((PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff x0 hR D (fun x => u (x,t0+τ*t)) 2).mpr hm).const_smul K⁻¹
    rw [hpre] at hm'
    refine ⟨?_,?_⟩
    · change MemLp (fun x => K⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x,t0+τ*t)) 2
        (volume.restrict (PParabolic.euclideanBall r)) at hm'
      simpa only [if_neg htzero,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hm'
    · rw [isOpen_Ioo.nhdsWithin_eq htphys] at hl
      have htime : Tendsto (fun a : ℝ => t0+τ*a) (𝓝[Ico (0:ℝ) L] t) (𝓝 (t0+τ*t)) :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hh := affine_l2_difference_tendsto x0 t0 hR K D u (fun x => u (x,t0+τ*t)) (hl.comp htime)
      rw [hpre] at hh
      apply hh.congr'
      have hpositive : ∀ᶠ a in 𝓝[Ico (0:ℝ) L] t, 0 < a :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds htpos)
      filter_upwards [hpositive] with a ha
      congr 1
      funext x
      simp only [if_neg ha.ne',if_neg htzero,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpace]

private theorem affine_dual_from_source_energy
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hp : 2 < p.val) (Uspace : Set (PParabolic.Space n))
    (hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) Uspace s T u G)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    (K a b : ℝ) (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hEU : closure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R '' D) ⊆ Uspace)
    (hsa : s < t0+τ*a) (hab : a < b) (hbT : t0+τ*b < T) :
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          (∫ x, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR
  let E := PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹ ⁻¹' D
  have hE : E=PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R '' D := by
    dsimp only [E]
    rw [PParabolic.Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq x0 hR]
    exact (e.image_eq_preimage_symm D).symm
  let hoE : IsOpen E := ho.preimage (show Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹) from
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph (-(R⁻¹ • x0)) (inv_pos.mpr hR)).continuous)
  obtain ⟨hbE,J,hJ,_hJgrad⟩ := PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_pushed_dirichlet_tests hn p x0 hR D ho hb
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' E=D := by
    rw [hE]
    exact e.injective.preimage_image D
  have hab' : t0+τ*a < t0+τ*b := add_lt_add_right (mul_lt_mul_of_pos_left hab hτ) _
  obtain ⟨d0,hd0,hder⟩ := source_energy_raw_dual hn p
    (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) Uspace s T u G hpaths
    E hoE hbE hbE.isCompact_closure (hE.symm ▸ hEU)
    (t0+τ*a) (t0+τ*b) hsa hab' hbT
  let A : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoE hbE →L[ℝ] PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    (ContinuousLinearMap.compL ℝ _ _ ℝ).flip J
  let c := (τ/K)*(R^n)⁻¹
  let d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun t => c • A (d0 (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t))
  have hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (A.comp_memLp' (PParabolic.Regularity.Internal.LocalEnergy.Scaling.memLp_energyTimeAffine t0 τ hτ a b p.dual.q d0 hd0)).const_smul c
  refine ⟨d,hd,?_⟩
  intro v φ hφ hcφ hsφ
  let ψ := fun t : ℝ => φ ((t-t0)/τ)
  let et := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph t0 hτ
  have hψeq : ψ=φ ∘ et.symm := by
    funext t
    rw [Function.comp_apply,PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph_symm_apply]
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (by fun_prop)
  have hcψ : HasCompactSupport ψ := by rw [hψeq];exact hcφ.comp_homeomorph et.symm
  have hsψ : tsupport ψ ⊆ Ioo (t0+τ*a) (t0+τ*b) := by
    rw [hψeq,tsupport_comp_eq_preimage]
    intro t ht
    have ht' := hsφ ht
    rw [show et.symm t=(t-t0)/τ from PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph_symm_apply t0 hτ t] at ht'
    exact ⟨by have hh := (lt_div_iff₀ hτ).mp ht'.1;linarith only [hh],
      by have hh := (div_lt_iff₀ hτ).mp ht'.2;linarith only [hh]⟩
  have hψder (t : ℝ) : deriv ψ t=τ⁻¹*deriv φ ((t-t0)/τ) := by
    have hh := ((hφ.differentiable (by simp)).differentiableAt (x := (t-t0)/τ)).hasDerivAt.comp t
      (((hasDerivAt_id t).sub_const t0).div_const τ)
    change HasDerivAt ψ _ t at hh
    rw [hh.deriv]
    ring
  have htψ (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ψ (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t).val=φ t.val := by
    change φ ((t0+τ*t.val-t0)/τ)=_
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have htder (t : PParabolic.FunctionSpaces.Evolution.Time a b) : deriv ψ (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t).val=τ⁻¹*deriv φ t.val := by
    rw [hψder]
    change τ⁻¹*deriv φ ((t0+τ*t.val-t0)/τ)=_
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have htest : (fun x => (J v).scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.scalarLp := by
    have hh := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 hR E
      (fun x => (J v).scalarLp x=v.scalarLp (e.symm x))).mpr (hJ v)
    rw [hpre] at hh
    filter_upwards [hh] with x hx
    change (J v).scalarLp (e x)=v.scalarLp (e.symm (e x)) at hx
    rw [e.symm_apply_apply] at hx
    exact hx
  let F := fun t : PParabolic.FunctionSpaces.Evolution.Time (t0+τ*a) (t0+τ*b) => ∫ x, u (x,t.val)*(J v).scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure E
  have hpair (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (∫ x, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      K⁻¹*(R^n)⁻¹*F (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t) := by
    calc
      _ = K⁻¹*(∫ x, u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x,t0+τ*t.val)*(J v).scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [htest] with x hx
        rw [hx]
        simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
        ring
      _ = _ := by
        have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace x0 hR E (fun x => u (x,t0+τ*t.val)*(J v).scalarLp x)
        rw [hpre] at hi
        rw [hi]
        simp only [F,PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine_val]
        ring
  have hleft (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (∫ x, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv φ t.val =
      c*(F (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t)*deriv ψ (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t).val) := by
    rw [hpair,htder]
    dsimp only [c]
    field_simp
  have hright (t : PParabolic.FunctionSpaces.Evolution.Time a b) : d t v*φ t.val=
      c*(d0 (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t) (J v)*ψ (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t).val) := by
    rw [htψ]
    change (c*(d0 (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t) (J v)))*φ t.val=_
    ring
  simp_rw [hleft,hright]
  rw [integral_const_mul,integral_const_mul,
    PParabolic.Regularity.Internal.LocalEnergy.Scaling.integral_energyTimeAffine t0 τ hτ a b (fun t => F t*deriv ψ t.val),
    PParabolic.Regularity.Internal.LocalEnergy.Scaling.integral_energyTimeAffine t0 τ hτ a b (fun t => d0 t (J v)*ψ t.val)]
  have he := hder (J v) ψ hψ hcψ hsψ
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time (t0+τ*a) (t0+τ*b), F t*deriv ψ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure _ _) = _ at he
  rw [he]
  ring

private theorem normalized_source_bounded_energy_trace {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (x0 : PParabolic.Space n) (s T t0 R τ K L : ℝ)
    (hR : 0 < R) (hτ : 0 < τ) (hK : 0 < K) (hL : 0 < L)
    (ht0 : t0 ∈ Ico s T) (hend : t0+τ*L = T)
    (hscale : τ*K^(p.val-2)/R^p.val = 1)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (f : PParabolic.Space n → ℝ)
    (hraw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T) u G)
    (hnon : ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T), 0 ≤ u z)
    (hbound : MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T)))
    (hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s T u G)
    (hslice : ∀ r : ℝ, 0 < r → r < 8*R → ∀ t ∈ Ioo s T,
      MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun a => eLpNorm (fun x => u (x,a)-u (x,t)) 2
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo s T] t) (𝓝 0))
    (htrace : ∀ r : ℝ, 0 < r → r < 8*R →
      MemLp f 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun a => eLpNorm (fun x => u (x,a)-f x) 2
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t0 T] t0) (𝓝 0)) :
    let v := fun z : PParabolic.Space n × ℝ => if z.2=0 then K⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z.1)
      else PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u z
    PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R τ K G) := by
  let v := fun z : PParabolic.Space n × ℝ => if z.2=0 then K⁻¹*f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z.1)
    else PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u z
  change PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R τ K G)
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*8)
  have hgeom : D = PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) := by
    simp only [D,PParabolic.FunctionSpaces.quantitativePhysicalBall,PParabolic.Regularity.LocalEnergy.Hot.spatialBall,mul_comm R 8]
  have hQsub : D ×ˢ Ioo t0 T ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T := by
    intro z hz
    exact ⟨hgeom ▸ hz.1,lt_of_le_of_lt ht0.1 hz.2.1,hz.2.2⟩
  have hsource := hraw.restrict_open hQsub
    ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (R*8)).prod isOpen_Ioo)
  have hscaled : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 8 ×ˢ Ioo 0 L)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R τ K G) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Scaling.raw_supersolution_scaled_ball p x0 t0 hR hτ hK hscale
    simpa only [mul_zero,add_zero,hend] using hsource
  have heq : EqOn (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u) v (PParabolic.euclideanBall 8 ×ˢ Ioo 0 L) := by
    intro z hz
    exact (if_neg hz.2.1.ne').symm
  have hvraw := hscaled.congr_on ((PParabolic.Analysis.isOpen_euclideanBall 8).prod isOpen_Ioo).measurableSet heq
  let M := (eLpNorm u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T))).toReal
  have hM : ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T), 0 ≤ u z ∧ u z ≤ M := by
    have hfin : eLpNormEssSup u (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T)) ≠ ∞ := by
      simpa only [eLpNorm_exponent_top hbound.aestronglyMeasurable] using hbound.eLpNorm_ne_top
    filter_upwards [hnon,enorm_ae_le_eLpNormEssSup u
      (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T))] with z hz hb
    refine ⟨hz,(le_abs_self _).trans ?_⟩
    simpa only [M, eLpNorm_exponent_top hbound.aestronglyMeasurable, toReal_eNorm, Real.norm_eq_abs] using ENNReal.toReal_mono hfin hb
  have hphys : ∀ᵐ z ∂(volume.restrict D).prod
      (volume.restrict (Ioo (t0+τ*0) (t0+τ*L))), 0 ≤ u z ∧ u z ≤ M := by
    simpa only [mul_zero,add_zero,hend,Measure.prod_restrict,← Measure.volume_eq_prod] using
      hM.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl))
  have hpull := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 t0 hR hτ D
    (Ioo (t0+τ*0) (t0+τ*L)) (fun z => 0 ≤ u z ∧ u z ≤ M)).mpr hphys
  rw [show PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D = PParabolic.euclideanBall 8 from PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR 8,
    PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hτ] at hpull
  have hvbound : ∃ N : ℝ, ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall 8 ×ˢ Ioo 0 L),
      0 ≤ v z ∧ v z ≤ N := by
    refine ⟨K⁻¹*M,?_⟩
    have hpull' : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall 8 ×ˢ Ioo 0 L),
        0 ≤ u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ z) ∧ u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ z) ≤ M := by
      simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hpull
    filter_upwards [hpull',ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall 8).prod isOpen_Ioo).measurableSet]
      with z hz hzQ
    rw [← heq hzQ]
    exact ⟨mul_nonneg (inv_pos.mpr hK).le hz.1,mul_le_mul_of_nonneg_left hz.2 (inv_pos.mpr hK).le⟩
  refine ⟨hvraw,hvbound,?_,patched_affine_l2_slices x0 s T t0 R τ K L hR hτ hL ht0 hend u f hslice htrace⟩
  intro E ho hb hE8 a b ha hab hbL
  have hEU : closure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R '' E) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) := by
    change closure ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR) '' E) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)
    rw [← (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).image_closure]
    rintro x ⟨y,hy,rfl⟩
    have hball := hE8 hy
    change y ∈ PParabolic.euclideanBall 8 at hball
    rw [← PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR 8] at hball
    simpa only [mem_preimage,PParabolic.Equation.LocalEnergy.Scaling.coe_affineSpaceHomeomorph,PParabolic.FunctionSpaces.quantitativePhysicalBall,PParabolic.Regularity.LocalEnergy.Hot.spatialBall,mul_comm R 8] using hball
  have hsa : s < t0+τ*a := lt_of_le_of_lt ht0.1 (lt_add_of_pos_right t0 (mul_pos hτ ha))
  have hbT : t0+τ*b < T := by
    rw [← hend]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hbL hτ) t0
  obtain ⟨d,hd,hder⟩ := affine_dual_from_source_energy hp _ hpaths x0 t0 hR hτ K a b E ho hb hEU hsa hab hbT
  refine ⟨d,hd,?_⟩
  intro w φ hφ hcφ hsφ
  have he := hder w φ hφ hcφ hsφ
  calc
    _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (∫ x, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)*w.scalarLp x
        ∂PParabolic.FunctionSpaces.spatialMeasure E)*deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      apply integral_congr_ae
      filter_upwards with t
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      simp only [v,if_neg (lt_trans ha t.property.1).ne']
    _ = _ := he

private theorem bounded_energy_trace_nonneg_initial {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {L : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hL : 0 < L)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L u G) (r : ℝ) (hr : 0 < r) (hr8 : r < 8) :
    ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall r), 0 ≤ u (x,0) := by
  let μ := volume.restrict (PParabolic.euclideanBall (n := n) r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall r).measure_lt_top.ne
  have hsub : Icc (0:ℝ) (L/2) ⊆ Ico 0 L := by
    intro t ht
    exact ⟨ht.1,ht.2.trans_lt (by linarith only [hL])⟩
  have hQsub : PParabolic.euclideanBall (n := n) r ×ˢ Ioo 0 (L/2) ⊆ PParabolic.euclideanBall 8 ×ˢ Ioo 0 L := by
    intro z hz
    exact ⟨lt_trans hz.1 hr8,hz.2.1,hz.2.2.trans (by linarith only [hL])⟩
  have hnon : ∀ᵐ z ∂μ.prod (volume.restrict (Ioo 0 (L/2))), 0 ≤ u z := by
    have hh := hu.2.1.choose_spec.mono (fun _ hz => hz.1)
    have hh' := hh.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl))
    simpa only [μ,Measure.prod_restrict,← Measure.volume_eq_prod] using hh'
  exact PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_closed_slice_lower_bound μ 0 (L/2) 0 (half_pos hL) u
    (fun t ht => (hu.2.2.2 r hr hr8 t (hsub ht)).1)
    (fun t ht => (hu.2.2.2 r hr hr8 t (hsub ht)).2.mono_left (nhdsWithin_mono _ hsub))
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hnon) 0 ⟨le_rfl,(half_pos hL).le⟩

private theorem bounded_energy_trace_restrict {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {L H : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hHL : H ≤ L)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L u G) : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 H u G := by
  have hI : Ioo (0:ℝ) H ⊆ Ioo 0 L := fun _ ht => ⟨ht.1,ht.2.trans_le hHL⟩
  have hIc : Ico (0:ℝ) H ⊆ Ico 0 L := fun _ ht => ⟨ht.1,ht.2.trans_le hHL⟩
  have hQ := Set.prod_mono (subset_refl (PParabolic.euclideanBall (n := n) 8)) hI
  refine ⟨hu.1.restrict_open hQ ((PParabolic.Analysis.isOpen_euclideanBall 8).prod isOpen_Ioo),?_,?_,?_⟩
  · obtain ⟨M,hM⟩ := hu.2.1
    exact ⟨M,hM.filter_mono (ae_mono (Measure.restrict_mono hQ le_rfl))⟩
  · intro D ho hb hD a b ha hab hbH
    exact hu.2.2.1 D ho hb hD a b ha hab (hbH.trans_le hHL)
  · intro r hr hr8 t ht
    obtain ⟨hm,hl⟩ := hu.2.2.2 r hr hr8 t (hIc ht)
    exact ⟨hm,hl.mono_left (nhdsWithin_mono _ hIc)⟩

private theorem receiver_order_affine_radius {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R τ K : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hK : 0 < K)
    (r a b μ : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (horder : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) r ×ˢ Ioo a b),
      μ ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u y) :
    ∀ᵐ y ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r) ×ˢ Ioo (t0+τ*a) (t0+τ*b)),
      μ*K ≤ u y := by
  have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 t0 hR hτ (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r))
    (Ioo (t0+τ*a) (t0+τ*b)) (fun y => μ*K ≤ u y)
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR,PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hτ] at hi
  simp only [Measure.prod_restrict,← Measure.volume_eq_prod] at hi
  apply hi.mp
  have hh : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) r ×ˢ Ioo a b),
      μ*K ≤ u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ y) := by
    filter_upwards [horder] with y hy
    exact (le_div_iff₀ hK).mp (by simpa only
      [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,inv_mul_eq_div] using hy)
  simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hh

end


section
open Wiener.Evolution Scaling

private theorem exists_actual_trace_harnack (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Mc H ϑ C1 C2 : ℝ, 0 < Mc ∧ 0 < H ∧ 0 < ϑ ∧
      C1 = H*Mc^(p.val-2) ∧ C2 = Mc/ϑ ∧ 0 < C1 ∧ 0 < C2 ∧
      ∀ (x0 : PParabolic.Space n) (R s T t : ℝ), 0 < R → t ∈ Ico s T →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s T u G ∧
        (∀ r : ℝ, 0 < r → r < 8*R → ∀ τ ∈ Ioo s T,
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo s T] τ) (𝓝 0)) →
      ∀ f : PParabolic.Space n → ℝ,
      (∀ r : ℝ, 0 < r → r < 8*R → MemLp f 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
        Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-f x) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t T] t) (𝓝 0)) →
      let S := T-t
      let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
      0 ≤ M ∧ (M = 0 ∨ (0 < M ∧
        let K := M/Mc
        let L := K^(p.val-2)*S/R^p.val
        let v := fun z : PParabolic.Space n × ℝ =>
          if z.2 = 0 then K⁻¹*f (x0+R • z.1)
          else K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let F := fun z : PParabolic.Space n × ℝ => (R/K) • G (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let Θ := min S (C1*R^p.val*M^(2-p.val))
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧
        (∀ x : PParabolic.Space n, v (x,0) = K⁻¹*f (x0+R • x)) ∧
        (∀ z : PParabolic.Space n × ℝ, 0 < z.2 →
          v z = K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)) ∧
        (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
          (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, v (x,0)) = Mc ∧
        0 < Θ ∧ Θ ≤ S ∧
        (H ≤ L → Θ = H*R^p.val*K^(2-p.val) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (H/2) H), ϑ ≤ v z) ∧
          (M : EReal) ≤ (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))) ∧
        (L < H → Θ = S ∧ M < (C1*R^p.val/S)^(1/(p.val-2))) ∧
        (M : EReal) ≤ ((C1*R^p.val/S)^(1/(p.val-2)) : ℝ) +
          (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ))))) := by
  obtain ⟨Mc,σ,Th,Tc,ϑh,ϑc,Dh,Dc,bh,bc,κ,S0,b,Tq,μq,N,D,H,ϑ,h⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_normalized_harnack_receiver_construction n hn p hp
  rcases h with ⟨hMc,_hσ,_hTh,_hTc,_hϑh,_hϑc,_hDh,_hDc,_hbh,_hbc,_hκ,
    _hS0,hS0pos,_hb,_hbsmall,_hpersist,_hTq,_hμq,_hN,_hNsmall,_hD,hDlong,
    hHdef,_hϑdef,hϑ,_hcontain,hReceiver⟩
  have hS0 : 0 < S0 := (Real.rpow_pos_of_pos (by norm_num) p.val).trans hS0pos
  have hH : 0 < H := by rw [hHdef];linarith only [hS0,hDlong]
  let C1 := H*Mc^(p.val-2)
  let C2 := Mc/ϑ
  have hC1 : 0 < C1 := mul_pos hH (Real.rpow_pos_of_pos hMc _)
  have hC2 : 0 < C2 := div_pos hMc hϑ
  refine ⟨Mc,H,ϑ,C1,C2,hMc,hH,hϑ,rfl,rfl,hC1,hC2,?_⟩
  intro x0 R s T t hR ht u G hdata f htrace
  rcases hdata with ⟨⟨hraw,hnon,hbound⟩,hpaths,hslice⟩
  let S := T-t
  let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
  change 0 ≤ M ∧ _
  have hS : 0 < S := sub_pos.mpr ht.2
  have hRp : 0 < R^p.val := Real.rpow_pos_of_pos hR _
  have hL0 : 0 < S/R^p.val := div_pos hS hRp
  have hend0 : t+R^p.val*(S/R^p.val) = T := by
    rw [mul_div_cancel₀ S hRp.ne'];dsimp only [S];ring
  have hscale0 : R^p.val*(1:ℝ)^(p.val-2)/R^p.val = 1 := by
    rw [Real.one_rpow,mul_one,div_self hRp.ne']
  have hnorm0 := normalized_source_bounded_energy_trace hn p hp x0 s T t R
    (R^p.val) 1 (S/R^p.val) hR hRp (by norm_num) hL0 ht hend0 hscale0
    u G f hraw hnon hbound hpaths hslice htrace
  have hn0 := bounded_energy_trace_nonneg_initial hL0 hnorm0 1 (by norm_num) (by norm_num)
  have hnf : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) 1), 0 ≤ f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x) := by
    simpa only [if_true,inv_one,one_mul] using hn0
  have hMnonneg : 0 ≤ M := by
    have hi := mul_nonneg (inv_nonneg.mpr (ENNReal.toReal_nonneg :
      0 ≤ (volume (PParabolic.euclideanBall (n := n) 1)).toReal)) (integral_nonneg_of_ae hnf)
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.spatial_average_affine x0 hR 1 f] at hi
    simpa only [M,PParabolic.FunctionSpaces.quantitativePhysicalBall,PParabolic.Regularity.LocalEnergy.Hot.spatialBall,mul_one] using hi
  refine ⟨hMnonneg,?_⟩
  by_cases hMz : M=0
  · exact Or.inl hMz
  have hM : 0 < M := lt_of_le_of_ne hMnonneg (Ne.symm hMz)
  refine Or.inr ⟨hM,?_⟩
  let K := M/Mc
  let L := K^(p.val-2)*S/R^p.val
  let τ := K^(2-p.val)*R^p.val
  let v := fun z : PParabolic.Space n × ℝ => if z.2=0 then K⁻¹*f (x0+R • z.1)
    else K⁻¹*u (x0+R • z.1,t+τ*z.2)
  let F := fun z : PParabolic.Space n × ℝ => (R/K) • G (x0+R • z.1,t+τ*z.2)
  let Θ := min S (C1*R^p.val*M^(2-p.val))
  change PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧ _
  have hK : 0 < K := div_pos hM hMc
  have hL : 0 < L := div_pos (mul_pos (Real.rpow_pos_of_pos hK _) hS) hRp
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hK _) hRp
  have hτL : τ*L=S := harnack_clock_product p.val R K S hR hK
  have hend : t+τ*L = T := by rw [hτL];dsimp only [S];ring
  have hscale : τ*K^(p.val-2)/R^p.val=1 := by
    dsimp only [τ]
    rw [mul_assoc,mul_comm (R^p.val) _,← mul_assoc,
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.intrinsic_time_amplitude_balance p.val K hK,one_mul,div_self hRp.ne']
  have hnorm : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F :=
    normalized_source_bounded_energy_trace hn p hp x0 s T t R τ K L hR hτ hK hL ht hend hscale
      u G f hraw hnon hbound hpaths hslice htrace
  have havg : (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
      (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, v (x,0))=Mc := by
    have he := harnack_average_normalized x0 R M Mc hR hM hMc f rfl
    simpa only [v,if_true] using he
  have hclock : C1*R^p.val*M^(2-p.val) = τ*H := by
    rw [harnack_waiting_time_identity p.val H R M Mc hM hMc]
    dsimp only [τ,K]
    ring
  have hΘ : 0 < Θ := lt_min hS (mul_pos (mul_pos hC1 hRp) (Real.rpow_pos_of_pos hM _))
  have hΘS : Θ ≤ S := min_le_left _ _
  have hlong : H ≤ L → Θ=H*R^p.val*K^(2-p.val) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (H/2) H),ϑ ≤ v z) ∧
      (M : EReal) ≤ (C2 : EReal)*essInf (fun z => (u z : EReal))
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ))) := by
    intro hHL
    have hτH : τ*H ≤ S := (mul_le_mul_of_nonneg_left hHL hτ.le).trans_eq hτL
    have hΘeq : Θ=τ*H := by dsimp only [Θ];rw [hclock,min_eq_right hτH]
    have hRec := (hReceiver v F (bounded_energy_trace_restrict hHL hnorm) havg.ge).2.2.2.2
    refine ⟨?_,hRec,?_⟩
    · rw [hΘeq];dsimp only [τ];ring
    · have hscaled : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo (H/2) H),
          ϑ ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t R τ K u z := by
        have hRec' : ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo (H/2) H),ϑ ≤ v z := by
          simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,PParabolic.euclideanBall,sub_zero] using hRec
        filter_upwards [hRec',ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo).measurableSet]
          with z hz hzQ
        have hzpos : 0 < z.2 := (half_pos hH).trans hzQ.2.1
        simpa only [v,if_neg hzpos.ne',PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hz
      have hback := receiver_order_affine_radius x0 t hR hτ hK 4 (H/2) H ϑ u hscaled
      have htop : t+τ*H=t+Θ := by rw [hΘeq]
      have hbottom : t+τ*(H/2)=t+Θ/2 := by rw [hΘeq];ring
      have horder : ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)),ϑ*K ≤ u z := by
        simpa only [htop,hbottom,PParabolic.FunctionSpaces.quantitativePhysicalBall,PParabolic.Regularity.LocalEnergy.Hot.spatialBall,mul_comm R 4] using hback
      have hInf := le_essInf_of_ae_le ((ϑ*K : ℝ) : EReal)
        (horder.mono (fun _ hz => EReal.coe_le_coe_iff.mpr hz))
      have hprod : C2*(ϑ*K)=M := by dsimp only [C2,K];field_simp
      have hh := mul_le_mul_of_nonneg_left hInf (EReal.coe_nonneg.mpr hC2.le)
      simpa only [← EReal.coe_mul,hprod] using hh
  have hshort : L < H → Θ=S ∧ M < (C1*R^p.val/S)^(1/(p.val-2)) := by
    intro hLH
    have hST : S < τ*H := by rw [← hτL];exact mul_lt_mul_of_pos_left hLH hτ
    refine ⟨?_,harnack_short_horizon_bound p.val H R M Mc S hp hH hR hM hMc hS hLH⟩
    dsimp only [Θ]
    rw [hclock,min_eq_left hST.le]
  refine ⟨hnorm,?_,?_,havg,hΘ,hΘS,hlong,hshort,?_⟩
  · intro x
    exact if_pos rfl
  · intro z hz
    exact if_neg hz.ne'
  · have hQsub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ) ⊆
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s T := by
      intro z hz
      refine ⟨?_,?_,?_⟩
      · change PParabolic.spatialLength (z.1-x0) < 8*R
        exact (show PParabolic.spatialLength (z.1-x0) < 4*R from hz.1).trans (by linarith only [hR])
      · have htlow : t < t+Θ/2 := lt_add_of_pos_right _ (half_pos hΘ)
        exact lt_of_le_of_lt ht.1 (htlow.trans hz.2.1)
      · exact hz.2.2.trans_le (by have hh := add_le_add_right hΘS t;dsimp only [S] at hh;linarith only [hh])
    have hnonQ := hnon.filter_mono (ae_mono (Measure.restrict_mono hQsub le_rfl))
    have hInf0 := le_essInf_of_ae_le (0:EReal) (hnonQ.mono fun _ hz => EReal.coe_nonneg.mpr hz)
    have hcorr : 0 ≤ (C1*R^p.val/S)^(1/(p.val-2)) := Real.rpow_nonneg (by positivity) _
    by_cases hHL : H ≤ L
    · exact (hlong hHL).2.2.trans (le_add_of_nonneg_left (EReal.coe_nonneg.mpr hcorr))
    · have hsmall := (hshort (lt_of_not_ge hHL)).2.le
      exact (EReal.coe_le_coe_iff.mpr hsmall).trans
        (le_add_of_nonneg_right (EReal.mul_nonneg (EReal.coe_nonneg.mpr hC2.le) hInf0))

end

/-- One structural tuple works for both the interior and prescribed-initial
cases. The original raw bottom is unrestricted. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_bounded_energy_harnack_construction (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Mc H ϑ C1 C2 : ℝ, 0 < Mc ∧ 0 < H ∧ 0 < ϑ ∧
      C1 = H*Mc^(p.val-2) ∧ C2 = Mc/ϑ ∧ 0 < C1 ∧ 0 < C2 ∧
      (∀ (x0 : PParabolic.Space n) (R t0 T0 : ℝ), 0 < R → 0 < T0 →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) t0 (t0+T0) u G ∧
        ∀ r : ℝ, 0 < r → r < (8*R) → ∀ τ ∈ Ioo t0 (t0+T0),
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t0 (t0+T0)] τ) (𝓝 0)) →
      ∀ t ∈ Ioo t0 (t0+T0),
      let f := fun x => u (x,t)
      let S := t0+T0-t
      let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
      0 ≤ M ∧
      (M = 0 ∨
        (0 < M ∧
        let K := M/Mc
        let L := K^(p.val-2)*S/R^p.val
        let v := fun z : PParabolic.Space n × ℝ =>
          if z.2 = 0 then K⁻¹*f (x0+R • z.1)
          else K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let F := fun z : PParabolic.Space n × ℝ => (R/K) • G (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let Θ := min S (C1*R^p.val*M^(2-p.val))
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧
        (∀ x : PParabolic.Space n, v (x,0) = K⁻¹*f (x0+R • x)) ∧
        (∀ z : PParabolic.Space n × ℝ, 0 < z.2 →
          v z = K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)) ∧
        (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
          (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, v (x,0)) = Mc ∧
        0 < Θ ∧ Θ ≤ S ∧
        (H ≤ L → Θ = H*R^p.val*K^(2-p.val) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (H/2) H), ϑ ≤ v z) ∧
          (M : EReal) ≤ (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))) ∧
        (L < H → Θ = S ∧ M < (C1*R^p.val/S)^(1/(p.val-2))) ∧
        (M : EReal) ≤ ((C1*R^p.val/S)^(1/(p.val-2)) : ℝ) +
          (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))))) ∧
      (∀ (x0 : PParabolic.Space n) (R t0 T0 : ℝ), 0 < R → 0 < T0 →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) t0 (t0+T0) u G ∧
        ∀ r : ℝ, 0 < r → r < (8*R) → ∀ τ ∈ Ioo t0 (t0+T0),
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t0 (t0+T0)] τ) (𝓝 0)) →
      ∀ u0 : PParabolic.Space n → ℝ,
      (∀ r : ℝ, 0 < r → r < 8*R →
          MemLp u0 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u0 x) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T0)) (𝓝 0)) →
      let t := t0
      let f := u0
      let S := t0+T0-t
      let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
      0 ≤ M ∧
      (M = 0 ∨
        (0 < M ∧
        let K := M/Mc
        let L := K^(p.val-2)*S/R^p.val
        let v := fun z : PParabolic.Space n × ℝ =>
          if z.2 = 0 then K⁻¹*f (x0+R • z.1)
          else K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let F := fun z : PParabolic.Space n × ℝ => (R/K) • G (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let Θ := min S (C1*R^p.val*M^(2-p.val))
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧
        (∀ x : PParabolic.Space n, v (x,0) = K⁻¹*f (x0+R • x)) ∧
        (∀ z : PParabolic.Space n × ℝ, 0 < z.2 →
          v z = K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)) ∧
        (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
          (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, v (x,0)) = Mc ∧
        0 < Θ ∧ Θ ≤ S ∧
        (H ≤ L → Θ = H*R^p.val*K^(2-p.val) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (H/2) H), ϑ ≤ v z) ∧
          (M : EReal) ≤ (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))) ∧
        (L < H → Θ = S ∧ M < (C1*R^p.val/S)^(1/(p.val-2))) ∧
        (M : EReal) ≤ ((C1*R^p.val/S)^(1/(p.val-2)) : ℝ) +
          (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))))) := by
  obtain ⟨Mc,H,ϑ,C1,C2,hMc,hH,hϑ,hC1,hC2,hC1pos,hC2pos,hCase⟩ :=
    Wiener.LocalEnergy.Hot.exists_actual_trace_harnack n hn p hp
  refine ⟨Mc,H,ϑ,C1,C2,hMc,hH,hϑ,hC1,hC2,hC1pos,hC2pos,?_,?_⟩
  · intro x0 R t0 T0 hR _hT0 u G hdata t ht
    have htrace : ∀ r : ℝ, 0 < r → r < 8*R →
        MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
        Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,t)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t (t0+T0)] t) (𝓝 0) := by
      intro r hr hr8
      obtain ⟨hm,hl⟩ := hdata.2.2.2.2 r hr hr8 t ht
      refine ⟨hm,hl.mono_left (nhdsWithin_mono _ ?_)⟩
      intro a ha
      exact ⟨ht.1.trans ha.1,ha.2⟩
    exact hCase x0 R t0 (t0+T0) t hR ⟨ht.1.le,ht.2⟩ u G ⟨⟨hdata.1,hdata.2.1,hdata.2.2.1⟩,hdata.2.2.2.1,hdata.2.2.2.2⟩ (fun x => u (x,t)) htrace
  · intro x0 R t0 T0 hR hT0 u G hdata u0 htr
    have htrace : ∀ r : ℝ, 0 < r → r < 8*R →
        MemLp u0 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
        Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u0 x) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t0 (t0+T0)] t0) (𝓝 0) := by
      intro r hr hr8
      obtain ⟨hm,hl⟩ := htr r hr hr8
      have hc := Wiener.LocalEnergy.Hot.continuousOn_l2_distance (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) t0 (t0+T0) u u0
        (fun a ha => (hdata.2.2.2.2 r hr hr8 a ha).1) hm
        (fun a ha => (hdata.2.2.2.2 r hr hr8 a ha).2)
      exact ⟨hm,Wiener.LocalEnergy.Hot.strong_initial_limit_of_essential t0 (t0+T0) _ hc hl⟩
    exact hCase x0 R t0 (t0+T0) t0 hR ⟨le_rfl,lt_add_of_pos_right t0 hT0⟩ u G ⟨⟨hdata.1,hdata.2.1,hdata.2.2.1⟩,hdata.2.2.2.1,hdata.2.2.2.2⟩ u0 htrace

/-- Public interior case on the original open cylinder, with no bottom trace. -/
theorem _root_.PParabolic.weakHarnack_degenerate (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Mc H ϑ C1 C2 : ℝ, 0 < Mc ∧ 0 < H ∧ 0 < ϑ ∧
      C1 = H*Mc^(p.val-2) ∧ C2 = Mc/ϑ ∧ 0 < C1 ∧ 0 < C2 ∧
      ∀ (x0 : PParabolic.Space n) (R t0 T0 : ℝ), 0 < R → 0 < T0 →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) t0 (t0+T0) u G ∧
        ∀ r : ℝ, 0 < r → r < (8*R) → ∀ τ ∈ Ioo t0 (t0+T0),
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t0 (t0+T0)] τ) (𝓝 0)) →
      ∀ t ∈ Ioo t0 (t0+T0),
      let f := fun x => u (x,t)
      let S := t0+T0-t
      let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
      0 ≤ M ∧
      (M = 0 ∨
        (0 < M ∧
        let K := M/Mc
        let L := K^(p.val-2)*S/R^p.val
        let v := fun z : PParabolic.Space n × ℝ =>
          if z.2 = 0 then K⁻¹*f (x0+R • z.1)
          else K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let F := fun z : PParabolic.Space n × ℝ => (R/K) • G (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let Θ := min S (C1*R^p.val*M^(2-p.val))
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧
        (∀ x : PParabolic.Space n, v (x,0) = K⁻¹*f (x0+R • x)) ∧
        (∀ z : PParabolic.Space n × ℝ, 0 < z.2 →
          v z = K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)) ∧
        (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
          (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, v (x,0)) = Mc ∧
        0 < Θ ∧ Θ ≤ S ∧
        (H ≤ L → Θ = H*R^p.val*K^(2-p.val) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (H/2) H), ϑ ≤ v z) ∧
          (M : EReal) ≤ (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))) ∧
        (L < H → Θ = S ∧ M < (C1*R^p.val/S)^(1/(p.val-2))) ∧
        (M : EReal) ≤ ((C1*R^p.val/S)^(1/(p.val-2)) : ℝ) +
          (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ))))) := by
  obtain ⟨Mc, H, ϑ, C1, C2, hMc, hH, hϑ, hC1, hC2, hC1pos, hC2pos,
    hInterior, hInitial⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_bounded_energy_harnack_construction n hn p hp
  exact ⟨Mc, H, ϑ, C1, C2, hMc, hH, hϑ, hC1, hC2, hC1pos, hC2pos, hInterior⟩

/-- Public initial case: the prescribed trace u0 supplies the average,
regardless of the raw values assigned to u at t0. -/
private theorem exists_bounded_energy_harnack_initial (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Mc H ϑ C1 C2 : ℝ, 0 < Mc ∧ 0 < H ∧ 0 < ϑ ∧
      C1 = H*Mc^(p.val-2) ∧ C2 = Mc/ϑ ∧ 0 < C1 ∧ 0 < C2 ∧
      ∀ (x0 : PParabolic.Space n) (R t0 T0 : ℝ), 0 < R → 0 < T0 →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) t0 (t0+T0) u G ∧
        ∀ r : ℝ, 0 < r → r < (8*R) → ∀ τ ∈ Ioo t0 (t0+T0),
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t0 (t0+T0)] τ) (𝓝 0)) →
      ∀ u0 : PParabolic.Space n → ℝ,
      (∀ r : ℝ, 0 < r → r < 8*R →
          MemLp u0 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u0 x) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T0)) (𝓝 0)) →
      let t := t0
      let f := u0
      let S := t0+T0-t
      let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
      0 ≤ M ∧
      (M = 0 ∨
        (0 < M ∧
        let K := M/Mc
        let L := K^(p.val-2)*S/R^p.val
        let v := fun z : PParabolic.Space n × ℝ =>
          if z.2 = 0 then K⁻¹*f (x0+R • z.1)
          else K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let F := fun z : PParabolic.Space n × ℝ => (R/K) • G (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let Θ := min S (C1*R^p.val*M^(2-p.val))
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧
        (∀ x : PParabolic.Space n, v (x,0) = K⁻¹*f (x0+R • x)) ∧
        (∀ z : PParabolic.Space n × ℝ, 0 < z.2 →
          v z = K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)) ∧
        (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
          (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, v (x,0)) = Mc ∧
        0 < Θ ∧ Θ ≤ S ∧
        (H ≤ L → Θ = H*R^p.val*K^(2-p.val) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (H/2) H), ϑ ≤ v z) ∧
          (M : EReal) ≤ (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))) ∧
        (L < H → Θ = S ∧ M < (C1*R^p.val/S)^(1/(p.val-2))) ∧
        (M : EReal) ≤ ((C1*R^p.val/S)^(1/(p.val-2)) : ℝ) +
          (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ))))) := by
  obtain ⟨Mc, H, ϑ, C1, C2, hMc, hH, hϑ, hC1, hC2, hC1pos, hC2pos,
    hInterior, hInitial⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_bounded_energy_harnack_construction n hn p hp
  exact ⟨Mc, H, ϑ, C1, C2, hMc, hH, hϑ, hC1, hC2, hC1pos, hC2pos, hInitial⟩

/-- Initial-time weak Harnack estimate with the original joint normalization constants. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_bounded_energy_harnack_initial (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Mc H ϑ C1 C2 : ℝ, 0 < Mc ∧ 0 < H ∧ 0 < ϑ ∧
      C1 = H*Mc^(p.val-2) ∧ C2 = Mc/ϑ ∧ 0 < C1 ∧ 0 < C2 ∧
      ∀ (x0 : PParabolic.Space n) (R t0 T0 : ℝ), 0 < R → 0 < T0 →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo t0 (t0+T0))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) t0 (t0+T0) u G ∧
        ∀ r : ℝ, 0 < r → r < (8*R) → ∀ τ ∈ Ioo t0 (t0+T0),
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo t0 (t0+T0)] τ) (𝓝 0)) →
      ∀ u0 : PParabolic.Space n → ℝ,
      (∀ r : ℝ, 0 < r → r < 8*R →
          MemLp u0 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u0 x) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T0)) (𝓝 0)) →
      let t := t0
      let f := u0
      let S := t0+T0-t
      let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, f x
      0 ≤ M ∧
      (M = 0 ∨
        (0 < M ∧
        let K := M/Mc
        let L := K^(p.val-2)*S/R^p.val
        let v := fun z : PParabolic.Space n × ℝ =>
          if z.2 = 0 then K⁻¹*f (x0+R • z.1)
          else K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let F := fun z : PParabolic.Space n × ℝ => (R/K) • G (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)
        let Θ := min S (C1*R^p.val*M^(2-p.val))
        PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 L v F ∧
        (∀ x : PParabolic.Space n, v (x,0) = K⁻¹*f (x0+R • x)) ∧
        (∀ z : PParabolic.Space n × ℝ, 0 < z.2 →
          v z = K⁻¹*u (x0+R • z.1,t+K^(2-p.val)*R^p.val*z.2)) ∧
        (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1)).toReal⁻¹*
          (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 1, v (x,0)) = Mc ∧
        0 < Θ ∧ Θ ≤ S ∧
        (H ≤ L → Θ = H*R^p.val*K^(2-p.val) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ Ioo (H/2) H), ϑ ≤ v z) ∧
          (M : EReal) ≤ (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ)))) ∧
        (L < H → Θ = S ∧ M < (C1*R^p.val/S)^(1/(p.val-2))) ∧
        (M : EReal) ≤ ((C1*R^p.val/S)^(1/(p.val-2)) : ℝ) +
          (C2 : EReal)*essInf (fun z => (u z : EReal))
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (t+Θ/2) (t+Θ))))) :=
  @Wiener.LocalEnergy.Hot.exists_bounded_energy_harnack_initial n hn p hp

end Wiener.LocalEnergy.Hot
