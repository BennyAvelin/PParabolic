/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.GraphEstimate
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.TraceEstimate
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Partition
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace

/-! Shrinking boundary layer moments from normal-ray calculus and finite smooth localization. -/
public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace Wiener.BoundaryTrace

private theorem layer_add_power (p : PParabolic.Exponent) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p.val ≤ (2 : ℝ) ^ (p.val - 1) * (a ^ p.val + b ^ p.val) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow (⟨a, ha⟩ : NNReal) (⟨b, hb⟩ : NNReal) p.one_lt.le

private theorem layer_ray_pointwise (p : PParabolic.Exponent) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc 0 a) :
    |f t| ^ p.val ≤ (2 : ℝ) ^ (p.val - 1) *
      (|f 0| ^ p.val + a ^ (p.val - 1) * (∫ s in Ioc (0 : ℝ) a, |deriv f s| ^ p.val)) := by
  let I : ℝ := ∫ s in Ioc (0 : ℝ) a, |deriv f s|
  let J : ℝ := ∫ s in Ioc (0 : ℝ) a, |deriv f s| ^ p.val
  have hI : 0 ≤ I := integral_nonneg (fun _ => abs_nonneg _)
  have hJ : 0 ≤ J := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hpq : p.val.HolderConjugate (Real.conjExponent p.val) := .conjExponent p.one_lt
  have hdf : MemLp (fun s => |deriv f s|) (ENNReal.ofReal p.val)
      (volume.restrict (Ioc (0 : ℝ) a)) :=
    ((hf.continuous_deriv le_rfl).abs.memLp_of_hasCompactSupport hc.deriv.abs).restrict _
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume.restrict (Ioc (0 : ℝ) a)) hpq
    (f := fun s => |deriv f s|) (g := fun _ => (1 : ℝ))
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => zero_le_one) hdf (memLp_const 1)
  have hmeasure : (volume.restrict (Ioc (0 : ℝ) a)).real univ = a := by
    simp [measureReal_def, Real.volume_Ioc, ha.le]
  have hIJ : I ≤ J ^ (1 / p.val) * a ^ (1 / Real.conjExponent p.val) := by
    simpa only [I, J, mul_one, Real.one_rpow, integral_const, hmeasure, smul_eq_mul] using hholder
  have hqpow : (1 / Real.conjExponent p.val) * p.val = p.val - 1 := by
    rw [one_div, mul_comm, ← div_eq_mul_inv, hpq.div_conj_eq_sub_one]
  have hIp : I ^ p.val ≤ a ^ (p.val - 1) * J := by
    have h := Real.rpow_le_rpow hI hIJ p.pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg hJ _) (Real.rpow_nonneg ha.le _),
      ← Real.rpow_mul hJ, ← Real.rpow_mul ha.le,
      one_div_mul_cancel p.pos.ne', Real.rpow_one, hqpow, mul_comm] at h
    exact h
  have hdiff : |f t - f 0| ≤ I := by
    have hFTC := intervalIntegral.integral_deriv_eq_sub
      (fun s _ => (hf.differentiable one_ne_zero) s) ((hf.continuous_deriv le_rfl).intervalIntegrable 0 t)
    rw [← hFTC, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, ‖deriv f s‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..a, ‖deriv f s‖ :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun _ => norm_nonneg _) ((hf.continuous_deriv le_rfl).norm.intervalIntegrable 0 a)
      _ = I := by rw [intervalIntegral.integral_of_le ha.le]; rfl
  have hft : |f t| ≤ |f 0| + I := by
    calc
      |f t| = |f t - f 0 + f 0| := by rw [sub_add_cancel]
      _ ≤ |f t - f 0| + |f 0| := abs_add_le _ _
      _ ≤ I + |f 0| := add_le_add hdiff le_rfl
      _ = |f 0| + I := add_comm _ _
  calc
    |f t| ^ p.val ≤ (|f 0| + I) ^ p.val := Real.rpow_le_rpow (abs_nonneg _) hft p.pos.le
    _ ≤ (2 : ℝ) ^ (p.val - 1) * (|f 0| ^ p.val + I ^ p.val) :=
      layer_add_power p (abs_nonneg _) hI
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hIp) (by positivity)

private theorem layer_ray_moment (p : PParabolic.Exponent) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioc (0 : ℝ) a, |f t| ^ p.val) ≤ (2 : ℝ) ^ (p.val - 1) *
      (a * |f 0| ^ p.val + a ^ p.val * (∫ t in Ioc (0 : ℝ) a, |deriv f t| ^ p.val)) := by
  have hfi : IntegrableOn (fun t => |f t| ^ p.val) (Ioc (0 : ℝ) a) :=
    ((hf.continuous.abs.rpow_const (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun b : ℝ => |b| ^ p.val) (by simp [p.pos.ne']))).integrableOn
  have hmeasure : (volume.restrict (Ioc (0 : ℝ) a)).real univ = a := by
    simp [measureReal_def, Real.volume_Ioc, ha.le]
  have hpower : a * a ^ (p.val - 1) = a ^ p.val := by
    calc
      a * a ^ (p.val - 1) = a ^ (1 : ℝ) * a ^ (p.val - 1) := by rw [Real.rpow_one]
      _ = a ^ ((1 : ℝ) + (p.val - 1)) := (Real.rpow_add ha _ _).symm
      _ = a ^ p.val := by congr 1; ring
  calc
    _ ≤ ∫ _t in Ioc (0 : ℝ) a, (2 : ℝ) ^ (p.val - 1) *
        (|f 0| ^ p.val + a ^ (p.val - 1) * (∫ s in Ioc (0 : ℝ) a, |deriv f s| ^ p.val)) :=
      setIntegral_mono_on hfi (integrable_const _) measurableSet_Ioc
        (fun t ht => layer_ray_pointwise p f hf hc ha ⟨ht.1.le, ht.2⟩)
    _ = _ := by
      rw [integral_const, hmeasure, smul_eq_mul]
      calc
        _ = (2 : ℝ) ^ (p.val - 1) * (a * |f 0| ^ p.val +
            (a * a ^ (p.val - 1)) * (∫ s in Ioc (0 : ℝ) a, |deriv f s| ^ p.val)) := by ring
        _ = _ := by rw [hpower]

private theorem layer_tangential_norm {n : ℕ} {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    (z : PParabolic.HilbertVec n) : ‖PParabolic.Analysis.Internal.tangentialPart e z‖ ≤ 2 * ‖z‖ := by
  have hi : ‖inner ℝ e z‖ ≤ ‖z‖ := by
    simpa only [he, one_mul] using norm_inner_le_norm e z
  calc
    ‖PParabolic.Analysis.Internal.tangentialPart e z‖ ≤ ‖z‖ + ‖inner ℝ e z • e‖ := norm_sub_le _ _
    _ = ‖z‖ + ‖inner ℝ e z‖ := by rw [norm_smul, he, mul_one]
    _ ≤ ‖z‖ + ‖z‖ := add_le_add le_rfl hi
    _ = 2 * ‖z‖ := (two_mul _).symm

private theorem layer_tangential_lipschitz {n : ℕ} {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1) :
    LipschitzWith (2 : NNReal) (PParabolic.Analysis.Internal.tangentialPart e) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  have hlin : PParabolic.Analysis.Internal.tangentialPart e z - PParabolic.Analysis.Internal.tangentialPart e w = PParabolic.Analysis.Internal.tangentialPart e (z - w) := by
    simp only [PParabolic.Analysis.Internal.tangentialPart, inner_sub_right, sub_smul]
    abel
  simpa only [dist_eq_norm, hlin, NNReal.coe_ofNat] using layer_tangential_norm he (z - w)

private theorem layer_graph_antilipschitz {n : ℕ} (x : PParabolic.HilbertVec n)
    {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1) (g : PParabolic.HilbertVec n → ℝ) :
    AntilipschitzWith (2 : NNReal) (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro u v
  have hiu := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
  have hiv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hself : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hdiff : PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g u - PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g v =
      ((u : PParabolic.HilbertVec n) - (v : PParabolic.HilbertVec n)) + (g u - g v) • e := by
    simp only [PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap, sub_smul]
    abel
  have hproj : PParabolic.Analysis.Internal.tangentialPart e (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g u - PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g v) =
      (u : PParabolic.HilbertVec n) - (v : PParabolic.HilbertVec n) := by
    rw [hdiff, PParabolic.Analysis.Internal.tangentialPart, inner_add_right, inner_sub_right, hiu, hiv,
      sub_self, inner_smul_right, hself, mul_one, zero_add, add_sub_cancel_right]
  have h := layer_tangential_norm he (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g u - PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g v)
  rw [hproj] at h
  exact h

private theorem layer_graph_map_le {n : ℕ} (x : PParabolic.HilbertVec n)
    {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1) {K : NNReal} {g : PParabolic.HilbertVec n → ℝ}
    (hg : LipschitzWith K g) {d : ℝ} (hd : 0 ≤ d) :
    (Measure.hausdorffMeasure d).map (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g) ≤
      ((2 : ℝ≥0∞) ^ d) • (Measure.hausdorffMeasure d) := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply (PParabolic.FunctionSpaces.Internal.BoundaryTrace.lipschitzWith_graphMap x he hg).continuous.measurable hA,
    Measure.smul_apply]
  exact (layer_graph_antilipschitz x he g).hausdorffMeasure_preimage_le hd A

private theorem layer_bounded_ne_univ {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : Bornology.IsBounded D) : D ≠ univ := by
  let _ : NeZero n := ⟨by omega⟩
  intro h
  have hu : Bornology.IsBounded (univ : Set (PParabolic.Space n)) := by rwa [h] at hD
  exact NormedSpace.unbounded_univ ℝ (PParabolic.Space n) hu

private theorem layer_height_bound {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hDbdd : Bornology.IsBounded D)
    {x : PParabolic.Space n} {r : ℝ} {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    {K : NNReal} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g)
    (hchart : ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r →
      (y ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (y - x))))
    {delta : ℝ} (hdelta : 0 < delta)
    (hsmall : (‖PParabolic.HilbertVec.ofVecL n‖ + 1) * delta < r / 2)
    {y : PParabolic.Space n} (hy : y ∈ D) (hyr : ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r / 2)
    (hyd : Metric.infDist y Dᶜ ≤ delta) :
    0 < inner ℝ e (PParabolic.HilbertVec.ofVec (y - x)) - g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) ∧
    inner ℝ e (PParabolic.HilbertVec.ofVec (y - x)) - g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) ≤
      (1 + 2 * (K : ℝ)) * (‖PParabolic.HilbertVec.ofVecL n‖ + 1) * delta := by
  obtain ⟨b, hb, hby⟩ := exists_mem_frontier_infDist_compl_eq_dist hy (layer_bounded_ne_univ hn hDbdd)
  have hyb : dist y b ≤ delta := hby ▸ hyd
  have hdiff : ‖PParabolic.HilbertVec.ofVec (y - b)‖ ≤ (‖PParabolic.HilbertVec.ofVecL n‖ + 1) * delta := by
    calc
      ‖PParabolic.HilbertVec.ofVec (y - b)‖ ≤ ‖PParabolic.HilbertVec.ofVecL n‖ * ‖y - b‖ := (PParabolic.HilbertVec.ofVecL n).le_opNorm _
      _ ≤ ‖PParabolic.HilbertVec.ofVecL n‖ * delta := mul_le_mul_of_nonneg_left hyb (norm_nonneg _)
      _ ≤ (‖PParabolic.HilbertVec.ofVecL n‖ + 1) * delta :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hdelta.le
  have hbx : ‖PParabolic.HilbertVec.ofVec (b - x)‖ < r := by
    have heq : PParabolic.HilbertVec.ofVec (b - x) = PParabolic.HilbertVec.ofVec (b - y) + PParabolic.HilbertVec.ofVec (y - x) := by
      change (PParabolic.HilbertVec.ofVecL n) (b - x) = (PParabolic.HilbertVec.ofVecL n) (b - y) + (PParabolic.HilbertVec.ofVecL n) (y - x)
      rw [← map_add, sub_add_sub_cancel]
    have hbyNorm : ‖PParabolic.HilbertVec.ofVec (b - y)‖ = ‖PParabolic.HilbertVec.ofVec (y - b)‖ := by
      change ‖(PParabolic.HilbertVec.ofVecL n) (b - y)‖ = ‖(PParabolic.HilbertVec.ofVecL n) (y - b)‖
      rw [← neg_sub y b, map_neg, norm_neg]
    calc
      ‖PParabolic.HilbertVec.ofVec (b - x)‖ ≤ ‖PParabolic.HilbertVec.ofVec (b - y)‖ + ‖PParabolic.HilbertVec.ofVec (y - x)‖ := by
        rw [heq]; exact norm_add_le _ _
      _ = ‖PParabolic.HilbertVec.ofVec (y - b)‖ + ‖PParabolic.HilbertVec.ofVec (y - x)‖ := by rw [hbyNorm]
      _ < r / 2 + r / 2 := add_lt_add (hdiff.trans_lt hsmall) hyr
      _ = r := add_halves _
  have hgb := PParabolic.FunctionSpaces.Internal.BoundaryTrace.frontier_eq_graph_of_chart hg hchart hb hbx
  let zy := PParabolic.HilbertVec.ofVec (y - x)
  let zb := PParabolic.HilbertVec.ofVec (b - x)
  have hsub : zy - zb = PParabolic.HilbertVec.ofVec (y - b) := by
    change (PParabolic.HilbertVec.ofVecL n) (y - x) - (PParabolic.HilbertVec.ofVecL n) (b - x) = (PParabolic.HilbertVec.ofVecL n) (y - b)
    rw [← map_sub, sub_sub_sub_cancel_right]
  have hi : |inner ℝ e zy - inner ℝ e zb| ≤ ‖zy - zb‖ := by
    rw [← inner_sub_right]
    simpa only [Real.norm_eq_abs, he, one_mul] using norm_inner_le_norm (𝕜 := ℝ) e (zy - zb)
  have hgg : |g (PParabolic.Analysis.Internal.tangentialPart e zb) - g (PParabolic.Analysis.Internal.tangentialPart e zy)| ≤
      2 * (K : ℝ) * ‖zy - zb‖ := by
    calc
      _ ≤ (K : ℝ) * dist (PParabolic.Analysis.Internal.tangentialPart e zb) (PParabolic.Analysis.Internal.tangentialPart e zy) := hg.dist_le_mul _ _
      _ ≤ (K : ℝ) * ((2 : NNReal) * dist zb zy) :=
        mul_le_mul_of_nonneg_left ((layer_tangential_lipschitz he).dist_le_mul zb zy) (NNReal.coe_nonneg _)
      _ = _ := by rw [dist_comm zb zy, dist_eq_norm]; norm_num; ring
  refine ⟨sub_pos.mpr ((hchart y (hyr.trans (by linarith [norm_nonneg (PParabolic.HilbertVec.ofVec (y - x))]))).mp hy), ?_⟩
  calc
    _ = (inner ℝ e zy - inner ℝ e zb) + (g (PParabolic.Analysis.Internal.tangentialPart e zb) - g (PParabolic.Analysis.Internal.tangentialPart e zy)) := by
      change inner ℝ e zy - g (PParabolic.Analysis.Internal.tangentialPart e zy) = _
      change g (PParabolic.Analysis.Internal.tangentialPart e zb) = inner ℝ e zb at hgb
      rw [hgb]
      ring
    _ ≤ |inner ℝ e zy - inner ℝ e zb| + |g (PParabolic.Analysis.Internal.tangentialPart e zb) - g (PParabolic.Analysis.Internal.tangentialPart e zy)| :=
      add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ ‖zy - zb‖ + 2 * (K : ℝ) * ‖zy - zb‖ := add_le_add hi hgg
    _ = (1 + 2 * (K : ℝ)) * ‖PParabolic.HilbertVec.ofVec (y - b)‖ := by rw [hsub]; ring
    _ ≤ (1 + 2 * (K : ℝ)) * ((‖PParabolic.HilbertVec.ofVecL n‖ + 1) * delta) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = _ := (mul_assoc ..).symm

private theorem layer_level_frontier {n : ℕ} {D : Set (PParabolic.Space n)}
    {x y : PParabolic.Space n} {r : ℝ} {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    (g : PParabolic.HilbertVec n → ℝ)
    (hchart : ∀ z : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (z - x)‖ < r →
      (z ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (z - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (z - x))))
    (hyr : ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r)
    (hlevel : g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) =
      inner ℝ e (PParabolic.HilbertVec.ofVec (y - x))) : y ∈ frontier D := by
  let curve : ℝ → PParabolic.Space n := fun t => y + t • e.toVec
  have hself : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hpath (t : ℝ) : PParabolic.HilbertVec.ofVec (curve t - x) = PParabolic.HilbertVec.ofVec (y - x) + t • e := by
    change (PParabolic.HilbertVec.ofVecL n) (y + t • e.toVec - x) = (PParabolic.HilbertVec.ofVecL n) (y - x) + t • e
    rw [show y + t • e.toVec - x = (y - x) + t • e.toVec by abel, map_add, map_smul]
    rfl
  have htp (z : PParabolic.HilbertVec n) (t : ℝ) : PParabolic.Analysis.Internal.tangentialPart e (z + t • e) = PParabolic.Analysis.Internal.tangentialPart e z := by
    simp only [PParabolic.Analysis.Internal.tangentialPart, inner_add_right, inner_smul_right, hself, mul_one, add_smul]
    abel
  have hlim : Tendsto curve (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    have hcont : Continuous curve := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [curve, zero_smul, add_zero] using
      ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hU : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖PParabolic.HilbertVec.ofVec (curve t - x)‖ < r := by
    have ho : IsOpen {z : PParabolic.Space n | ‖PParabolic.HilbertVec.ofVec (z - x)‖ < r} :=
      isOpen_lt (((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm)
        continuous_const
    exact hlim.eventually (ho.mem_nhds hyr)
  have hD : ∀ᶠ t in 𝓝[>] (0 : ℝ), curve t ∈ D := by
    filter_upwards [hU, self_mem_nhdsWithin] with t ht hpos
    apply (hchart (curve t) ht).mpr
    rw [hpath, htp, inner_add_right, inner_smul_right, hself, mul_one, hlevel]
    exact lt_add_of_pos_right _ hpos
  have hnot : y ∉ D := by
    intro hy
    have h := (hchart y hyr).mp hy
    rw [hlevel] at h
    exact lt_irrefl _ h
  rw [frontier_eq_closure_inter_closure]
  exact ⟨mem_closure_of_tendsto hlim hD, subset_closure hnot⟩

private theorem layer_graph_level {n : ℕ} (x : PParabolic.Space n) {e : PParabolic.HilbertVec n}
    (he : ‖e‖ = 1) (g : PParabolic.HilbertVec n → ℝ) (u : (ℝ ∙ e)ᗮ) :
    g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec - x))) =
      inner ℝ e (PParabolic.HilbertVec.ofVec ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec - x)) := by
  have hu := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
  have hself : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hz : PParabolic.HilbertVec.ofVec ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec - x) =
      (u : PParabolic.HilbertVec n) + g u • e := by
    rw [show PParabolic.HilbertVec.ofVec ((PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec - x) =
        PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec - PParabolic.HilbertVec.ofVec x from
      (PParabolic.HilbertVec.ofVecL n).map_sub _ _, PParabolic.HilbertVec.ofVec_toVec, PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap]
    abel
  rw [hz]
  have hi : inner ℝ e ((u : PParabolic.HilbertVec n) + g u • e) = g u := by
    rw [inner_add_right, inner_smul_right, hu, hself, mul_one, zero_add]
  rw [hi, PParabolic.Analysis.Internal.tangentialPart, hi, add_sub_cancel_right]

private theorem layer_boundary_graph_moment {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {x : PParabolic.Space n} {r : ℝ}
    {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    {K : NNReal} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g)
    (hchart : ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r →
      (y ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (y - x))))
    {phi : PParabolic.Space n → ℝ} (hphi : Continuous phi)
    (hs : tsupport phi ⊆ {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r}) :
    (∫⁻ u : (ℝ ∙ e)ᗮ, ‖phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec‖ₑ ^ p.val
        ∂Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)) ≤
      (2 : ℝ≥0∞) ^ ((n : ℝ) - 1) *
        ∫⁻ ξ : PParabolic.HilbertVec n, ‖phi ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D := by
  have hdim : (Module.finrank ℝ (ℝ ∙ e)ᗮ : ℝ) = (n : ℝ) - 1 := by
    rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.finrank_normalPlane hn he, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  rw [hdim]
  let F : PParabolic.HilbertVec n → ℝ≥0∞ := fun ξ => ‖phi ξ.toVec‖ₑ ^ p.val
  let B : Set (PParabolic.HilbertVec n) := PParabolic.HilbertVec.ofVec '' frontier D
  have hB : MeasurableSet B :=
    ((PParabolic.HilbertVec.continuousLinearEquivVec n).symm.toHomeomorph.isClosedMap _ isClosed_frontier).measurableSet
  have hF : Measurable F := by
    dsimp only [F]
    exact ((hphi.comp (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous).measurable.enorm).pow_const _
  have hFi : Measurable (B.indicator F) := hF.indicator hB
  have hpoint (u : (ℝ ∙ e)ᗮ) : F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u) =
      B.indicator F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u) := by
    by_cases hp : phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec = 0
    · have hz : F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u) = 0 := by
        simp only [F, hp, enorm_zero, ENNReal.zero_rpow_of_pos p.pos]
      rw [hz]
      exact (indicator_apply_eq_zero.mpr fun _ => hz).symm
    · have hloc := hs (subset_tsupport _ hp)
      have hb : (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec ∈ frontier D :=
        layer_level_frontier he g hchart hloc (layer_graph_level x he g u)
      apply (indicator_of_mem ?_ F).symm
      exact ⟨(PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec, hb, PParabolic.HilbertVec.ofVec_toVec _⟩
  calc
    _ = ∫⁻ u : (ℝ ∙ e)ᗮ, B.indicator F (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u)
        ∂Measure.hausdorffMeasure ((n : ℝ) - 1) := lintegral_congr hpoint
    _ = ∫⁻ ξ : PParabolic.HilbertVec n, B.indicator F ξ
        ∂(Measure.hausdorffMeasure ((n : ℝ) - 1)).map (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g) :=
      (lintegral_map hFi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.lipschitzWith_graphMap (PParabolic.HilbertVec.ofVec x) he hg).continuous.measurable).symm
    _ ≤ ∫⁻ ξ : PParabolic.HilbertVec n, B.indicator F ξ
        ∂((2 : ℝ≥0∞) ^ ((n : ℝ) - 1)) • (Measure.hausdorffMeasure ((n : ℝ) - 1)) :=
      lintegral_mono' (layer_graph_map_le (PParabolic.HilbertVec.ofVec x) he hg
        (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega)))) le_rfl
    _ = _ := by
      rw [lintegral_smul_measure, lintegral_indicator hB]
      rfl

private theorem layer_graph_ray_line {n : ℕ} (x e : PParabolic.HilbertVec n)
    (g : PParabolic.HilbertVec n → ℝ) (u : (ℝ ∙ e)ᗮ) (t : ℝ) :
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (u, t) = (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g u).toVec + t • e.toVec := by
  funext i
  change x i + u.val i + (g u + t) * e i = (x i + u.val i + g u * e i) + t * e i
  ring

private theorem layer_graph_collar {n : ℕ} {D : Set (PParabolic.Space n)} {x : PParabolic.Space n} {r : ℝ}
    {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1) (g : PParabolic.HilbertVec n → ℝ)
    (hchart : ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r →
      (y ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (y - x))))
    (u : (ℝ ∙ e)ᗮ) {a t : ℝ} (ht : 0 < t) (hta : t ≤ a) (ha : a < r / 2)
    (hyr : ‖PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t) - x)‖ < r / 2) :
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t) ∈ D ∧
      Metric.infDist (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t)) Dᶜ ≤
        (‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ + 1) * a := by
  let y := PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t)
  let b := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap (PParabolic.HilbertVec.ofVec x) e g u).toVec
  have hu := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
  have hself : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hcoord : PParabolic.HilbertVec.ofVec (y - x) = (u : PParabolic.HilbertVec n) + (g u + t) • e := by
    rw [show PParabolic.HilbertVec.ofVec (y - x) = PParabolic.HilbertVec.ofVec y - PParabolic.HilbertVec.ofVec x from
      (PParabolic.HilbertVec.ofVecL n).map_sub _ _]
    dsimp only [y, PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap]
    rw [PParabolic.HilbertVec.ofVec_toVec]
    abel
  have hi : inner ℝ e (PParabolic.HilbertVec.ofVec (y - x)) = g u + t := by
    rw [hcoord, inner_add_right, inner_smul_right, hu, hself, mul_one, zero_add]
  have hp : PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x)) = u := by
    rw [PParabolic.Analysis.Internal.tangentialPart, hi, hcoord, add_sub_cancel_right]
  have hr : 0 < r := by linarith only [hyr, norm_nonneg (PParabolic.HilbertVec.ofVec (y - x))]
  have hyD : y ∈ D := by
    apply (hchart y (hyr.trans (by linarith only [hr]))).mpr
    rw [hp, hi]
    exact lt_add_of_pos_right _ ht
  have hbase : PParabolic.HilbertVec.ofVec (b - x) = PParabolic.HilbertVec.ofVec (y - x) - t • e := by
    apply PiLp.ext
    intro i
    change x i + u.val i + g u * e i - x i =
      (x i + u.val i + (g u + t) * e i - x i) - t * e i
    ring
  have hbr : ‖PParabolic.HilbertVec.ofVec (b - x)‖ < r := by
    calc
      _ ≤ ‖PParabolic.HilbertVec.ofVec (y - x)‖ + ‖t • e‖ := by rw [hbase]; exact norm_sub_le _ _
      _ = ‖PParabolic.HilbertVec.ofVec (y - x)‖ + t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]
      _ < r / 2 + r / 2 := add_lt_add hyr (hta.trans_lt ha)
      _ = r := add_halves _
  have hbnot : b ∈ Dᶜ := by
    intro hbD
    have h := (hchart b hbr).mp hbD
    rw [layer_graph_level x he g u] at h
    exact lt_irrefl _ h
  have hv : ‖e.toVec‖ ≤ ‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ := by
    have heq : (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap e = e.toVec := rfl
    simpa only [he, mul_one, heq] using (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap.le_opNorm e
  refine ⟨hyD, ?_⟩
  calc
    Metric.infDist y Dᶜ ≤ dist y b := Metric.infDist_le_dist_of_mem hbnot
    _ = t * ‖e.toVec‖ := by
      change dist (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t)) b = _
      rw [layer_graph_ray_line, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    _ ≤ t * ‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ :=
      mul_le_mul_of_nonneg_left hv ht.le
    _ ≤ a * ‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ :=
      mul_le_mul_of_nonneg_right hta (norm_nonneg _)
    _ ≤ (‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ + 1) * a := by
      nlinarith only [norm_nonneg (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap,
        (ht.trans_le hta).le]

private theorem layer_interior_ball_depth {n : ℕ} (hn : 2 ≤ n) {D : Set (PParabolic.Space n)}
    (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D) {a : PParabolic.Space n} (ha : a ∈ D) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ y : PParabolic.Space n, dist y a < rho → rho < Metric.infDist y Dᶜ := by
  have hcompl : Dᶜ.Nonempty := nonempty_compl.mpr (layer_bounded_ne_univ hn hDbdd)
  have hpos : 0 < Metric.infDist a Dᶜ :=
    (hDopen.isClosed_compl.notMem_iff_infDist_pos hcompl).mp (by simpa only [mem_compl_iff, not_not] using ha)
  refine ⟨Metric.infDist a Dᶜ / 2, half_pos hpos, ?_⟩
  intro y hy
  have h := (Metric.lipschitz_infDist_pt Dᶜ).dist_le_mul a y
  have hdiff : Metric.infDist a Dᶜ - Metric.infDist y Dᶜ ≤ dist y a := by
    apply (le_abs_self _).trans
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm a y] using h
  linarith only [hy, hdiff]

private theorem layer_ray_enorm_scalar (p : PParabolic.Exponent) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) :
    (∫⁻ t in Ioc (0 : ℝ) a, ‖f t‖ₑ ^ p.val) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p.val - 1)) *
        (ENNReal.ofReal a * ‖f 0‖ₑ ^ p.val + (ENNReal.ofReal a) ^ p.val *
          ∫⁻ t in Ioc (0 : ℝ) a, ‖deriv f t‖ₑ ^ p.val) := by
  have hfi : IntegrableOn (fun t => |f t| ^ p.val) (Ioc (0 : ℝ) a) :=
    ((hf.continuous.abs.rpow_const (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun b : ℝ => |b| ^ p.val) (by simp [p.pos.ne']))).integrableOn
  have hdi : IntegrableOn (fun t => |deriv f t| ^ p.val) (Ioc (0 : ℝ) a) :=
    (((hf.continuous_deriv le_rfl).abs.rpow_const (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
      (hc.deriv.comp_left (g := fun b : ℝ => |b| ^ p.val) (by simp [p.pos.ne']))).integrableOn
  have hpowers (b : ℝ) : ENNReal.ofReal (|b| ^ p.val) = ‖b‖ₑ ^ p.val := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg b) p.pos.le, ← Real.norm_eq_abs, ofReal_norm]
  have h := ENNReal.ofReal_le_ofReal (layer_ray_moment p f hf hc ha)
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),
    ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ (fun _ => Real.rpow_nonneg (abs_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ (fun _ => Real.rpow_nonneg (abs_nonneg _) _)),
    ← ENNReal.ofReal_rpow_of_nonneg ha.le p.pos.le] at h
  simpa only [hpowers] using h

private theorem layer_graph_ray_moment {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.HilbertVec n)
    {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1) (g : PParabolic.HilbertVec n → ℝ) (u : (ℝ ∙ e)ᗮ)
    {a : ℝ} (ha : 0 < a) {phi : PParabolic.Space n → ℝ}
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hc : HasCompactSupport phi) :
    (∫⁻ t in Ioc (0 : ℝ) a, ‖phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (u, t))‖ₑ ^ p.val) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p.val - 1)) *
        (ENNReal.ofReal a * ‖phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g u).toVec‖ₑ ^ p.val +
          (ENNReal.ofReal a) ^ p.val * ∫⁻ t in Ioc (0 : ℝ) a,
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (u, t))‖ₑ ^ p.val) := by
  let b := (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g u).toVec
  let v := e.toVec
  let f : ℝ → ℝ := fun t => phi (b + t • v)
  have hv : v ≠ 0 := by
    intro hz
    have hzero : e = 0 := by
      apply (PParabolic.HilbertVec.continuousLinearEquivVec n).injective
      change v = (PParabolic.HilbertVec.continuousLinearEquivVec n) 0
      rwa [map_zero]
    rw [hzero, norm_zero] at he
    exact zero_ne_one he
  have hemb : Topology.IsClosedEmbedding (fun t : ℝ => b + t • v) :=
    (Homeomorph.addLeft b).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
  have hfc : HasCompactSupport f := hc.comp_isClosedEmbedding hemb
  have hfs : ContDiff ℝ 1 f := (hphi.of_le (by norm_num)).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd (t : ℝ) : deriv f t = fderiv ℝ phi (b + t • v) v := by
    simpa only [f, Function.comp_def, Pi.add_apply, id_eq, zero_add, one_smul] using
      (((hphi.differentiable (by simp)) (b + t • v)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t b).add ((hasDerivAt_id t).smul_const v))).deriv
  have hnorm (t : ℝ) : ‖deriv f t‖ ≤ ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (u, t))‖ := by
    rw [hd]
    change ‖fderiv ℝ phi (b + t • v) e.toVec‖ ≤ _
    rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.smoothSpatialGradient_pairing]
    simpa only [he, mul_one, layer_graph_ray_line, b, v] using
      norm_inner_le_norm (𝕜 := ℝ) (PParabolic.FunctionSpaces.smoothSpatialGradient phi (b + t • v)) e
  have h := layer_ray_enorm_scalar p f hfs hfc ha
  have hfline (t : ℝ) : f t = phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (u, t)) := by
    rw [layer_graph_ray_line]
  have hfzero : f 0 = phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g u).toVec := by simp only [f, zero_smul, add_zero, b]
  rw [hfzero] at h
  apply (show (∫⁻ t in Ioc (0 : ℝ) a, ‖phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (u, t))‖ₑ ^ p.val) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p.val - 1)) *
        (ENNReal.ofReal a * ‖phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g u).toVec‖ₑ ^ p.val +
          (ENNReal.ofReal a) ^ p.val * ∫⁻ t in Ioc (0 : ℝ) a, ‖deriv f t‖ₑ ^ p.val) from by
      simpa only [hfline] using h).trans
  apply mul_le_mul' le_rfl
  apply add_le_add le_rfl
  apply mul_le_mul' le_rfl
  apply lintegral_mono
  intro t
  exact ENNReal.rpow_le_rpow (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hnorm t)) p.pos.le

private theorem layer_graph_ray_continuous {n : ℕ} (x e : PParabolic.HilbertVec n)
    {K : NNReal} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g) :
    Continuous (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g) := by
  unfold PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap
  exact (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.comp
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).add
      (((hg.continuous.comp continuous_subtype_val).comp continuous_fst |>.add continuous_snd).smul continuous_const))

private theorem layer_height_ray {n : ℕ} (x : PParabolic.Space n) {e : PParabolic.HilbertVec n}
    (he : ‖e‖ = 1) (g : PParabolic.HilbertVec n → ℝ) (u : (ℝ ∙ e)ᗮ) (t : ℝ) :
    inner ℝ e (PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t) - x)) -
      g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t) - x))) = t := by
  have hu := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
  have hself : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hz : PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t) - x) =
      (u : PParabolic.HilbertVec n) + (g u + t) • e := by
    rw [show PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t) - x) =
        PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g (u, t)) - PParabolic.HilbertVec.ofVec x from
      (PParabolic.HilbertVec.ofVecL n).map_sub _ _, PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap, PParabolic.HilbertVec.ofVec_toVec]
    abel
  have hi : inner ℝ e ((u : PParabolic.HilbertVec n) + (g u + t) • e) = g u + t := by
    rw [inner_add_right, inner_smul_right, hu, hself, mul_one, zero_add]
  rw [hz, hi, PParabolic.Analysis.Internal.tangentialPart, hi, add_sub_cancel_right, add_sub_cancel_left]

private theorem layer_band_fubini {n : ℕ} (x e : PParabolic.HilbertVec n)
    {K : NNReal} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g)
    (a : ℝ) (H : PParabolic.Space n → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ z : (ℝ ∙ e)ᗮ × ℝ,
      (Ioc (0 : ℝ) a).indicator (fun t => H (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (z.1, t))) z.2
      ∂(Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume) =
      ∫⁻ u : (ℝ ∙ e)ᗮ, (∫⁻ t in Ioc (0 : ℝ) a, H (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (u, t)))
        ∂Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ) := by
  have hm : Measurable (fun z : (ℝ ∙ e)ᗮ × ℝ =>
      (Ioc (0 : ℝ) a).indicator (fun t => H (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (z.1, t))) z.2) := by
    change Measurable (((Prod.snd : (ℝ ∙ e)ᗮ × ℝ → ℝ) ⁻¹' Ioc (0 : ℝ) a).indicator
      (fun z => H (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g z)))
    exact (hH.comp (layer_graph_ray_continuous x e hg).measurable).indicator
      (measurableSet_Ioc.preimage measurable_snd)
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro u
  change (∫⁻ t : ℝ, (Ioc (0 : ℝ) a).indicator (fun t => H (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (u, t))) t) = _
  rw [lintegral_indicator measurableSet_Ioc]

private theorem layer_band_ray_moment {n : ℕ} (p : PParabolic.Exponent) (x : PParabolic.HilbertVec n)
    {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1) {K : NNReal} {g : PParabolic.HilbertVec n → ℝ}
    (hg : LipschitzWith K g) {a : ℝ} (ha : 0 < a) {phi : PParabolic.Space n → ℝ}
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hc : HasCompactSupport phi) :
    (∫⁻ z : (ℝ ∙ e)ᗮ × ℝ,
      (Ioc (0 : ℝ) a).indicator (fun t => ‖phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (z.1, t))‖ₑ ^ p.val) z.2
      ∂(Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p.val - 1)) *
        (ENNReal.ofReal a * (∫⁻ u : (ℝ ∙ e)ᗮ,
          ‖phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphMap x e g u).toVec‖ₑ ^ p.val
          ∂Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)) +
        (ENNReal.ofReal a) ^ p.val *
        (∫⁻ z : (ℝ ∙ e)ᗮ × ℝ,
          (Ioc (0 : ℝ) a).indicator
            (fun t => ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g (z.1, t))‖ₑ ^ p.val) z.2
          ∂(Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume)) := by
  have hF : Measurable (fun y => ‖phi y‖ₑ ^ p.val) := hphi.continuous.measurable.enorm.pow_const _
  have hG : Measurable (fun y => ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val) :=
    ((PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi (fun i => (hphi.continuous_fderiv (by simp)).clm_apply continuous_const))).measurable.enorm.pow_const _
  rw [layer_band_fubini x e hg a _ hF, layer_band_fubini x e hg a _ hG]
  apply (lintegral_mono (fun u => layer_graph_ray_moment p x he g u ha hphi hc)).trans_eq
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top)]
  exact (measurable_const.mul (((hphi.continuous.comp
    (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous).comp
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.lipschitzWith_graphMap x he hg).continuous).measurable.enorm.pow_const _))

private theorem layer_gradient_support {n : ℕ} (phi : PParabolic.Space n → ℝ) :
    Function.support (PParabolic.FunctionSpaces.smoothSpatialGradient phi) ⊆ tsupport phi := by
  intro y hy
  by_contra h
  apply hy
  apply PiLp.ext
  intro i
  change (fderiv ℝ phi y) (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [fderiv_of_notMem_tsupport ℝ h, zero_apply]

private theorem layer_ray_transport_integral {n : ℕ} (x e : PParabolic.HilbertVec n)
    {K : NNReal} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g)
    (c : NNReal)
    (hmap : ((Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume).map
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g) = c • (volume : Measure (PParabolic.Space n)))
    (H : PParabolic.Space n → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ z : (ℝ ∙ e)ᗮ × ℝ, H (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap x e g z)
      ∂(Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume) =
      (c : ℝ≥0∞) * ∫⁻ y : PParabolic.Space n, H y := by
  rw [← lintegral_map hH (layer_graph_ray_continuous x e hg).measurable,
    hmap, lintegral_smul_measure]
  rfl

private theorem layer_chart_band_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {x : PParabolic.Space n} {r : ℝ} {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    {K : NNReal} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g)
    (hchart : ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r →
      (y ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (y - x))))
    (c : NNReal)
    (hmap : ((Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume).map
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g) = c • (volume : Measure (PParabolic.Space n)))
    {delta a : ℝ} (hdelta : 0 < delta)
    (hsmall : (‖PParabolic.HilbertVec.ofVecL n‖ + 1) * delta < r / 2)
    (hheight : (1 + 2 * (K : ℝ)) * (‖PParabolic.HilbertVec.ofVecL n‖ + 1) * delta ≤ a)
    (ha : a < r / 2) {phi : PParabolic.Space n → ℝ}
    (hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (hc : HasCompactSupport phi)
    (hs : tsupport phi ⊆ {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r / 2}) :
    (c : ℝ≥0∞) * (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ delta}, ‖phi y‖ₑ ^ p.val) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p.val - 1)) *
        (ENNReal.ofReal a * ((2 : ℝ≥0∞) ^ ((n : ℝ) - 1)) *
          (∫⁻ ξ : PParabolic.HilbertVec n, ‖phi ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) +
        (ENNReal.ofReal a) ^ p.val * (c : ℝ≥0∞) *
          (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤
            (‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ + 1) * a},
            ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val)) := by
  let R := PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap (PParabolic.HilbertVec.ofVec x) e g
  let S : Set (PParabolic.Space n) := {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ delta}
  let T : Set (PParabolic.Space n) := {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤
    (‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ + 1) * a}
  let F : PParabolic.Space n → ℝ≥0∞ := fun y => ‖phi y‖ₑ ^ p.val
  let G : PParabolic.Space n → ℝ≥0∞ := fun y => ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val
  have hS : MeasurableSet S := hDopen.measurableSet.inter
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hT : MeasurableSet T := hDopen.measurableSet.inter
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hF : Measurable F := hphi.continuous.measurable.enorm.pow_const _
  have hG : Measurable G :=
    ((PParabolic.HilbertVec.ofVecL n).continuous.comp
      (continuous_pi (fun i => (hphi.continuous_fderiv (by simp)).clm_apply continuous_const))).measurable.enorm.pow_const _
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) hheight
  have hleft : (c : ℝ≥0∞) * (∫⁻ y in S, F y) ≤
      ∫⁻ z : (ℝ ∙ e)ᗮ × ℝ, (Ioc (0 : ℝ) a).indicator (fun t => F (R (z.1, t))) z.2
        ∂(Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume := by
    rw [← lintegral_indicator hS,
      ← layer_ray_transport_integral (PParabolic.HilbertVec.ofVec x) e hg c hmap _ (hF.indicator hS)]
    apply lintegral_mono
    intro z
    change S.indicator F (R z) ≤ (Ioc (0 : ℝ) a).indicator (fun t => F (R (z.1, t))) z.2
    by_cases hz : R z ∈ S
    · rw [indicator_of_mem hz]
      by_cases hphi0 : phi (R z) = 0
      · simp only [F, hphi0, enorm_zero, ENNReal.zero_rpow_of_pos p.pos, zero_le]
      · have hloc := hs (subset_tsupport _ hphi0)
        have hh := layer_height_bound hn hDbdd he hg hchart hdelta hsmall hz.1 hloc hz.2
        rw [layer_height_ray x he g z.1 z.2] at hh
        rw [indicator_of_mem (show z.2 ∈ Ioc (0 : ℝ) a from ⟨hh.1, hh.2.trans hheight⟩)]
    · rw [indicator_of_notMem hz]
      exact zero_le
  have hright :
      (∫⁻ z : (ℝ ∙ e)ᗮ × ℝ, (Ioc (0 : ℝ) a).indicator (fun t => G (R (z.1, t))) z.2
        ∂(Measure.hausdorffMeasure (Module.finrank ℝ (ℝ ∙ e)ᗮ)).prod volume) ≤
        (c : ℝ≥0∞) * (∫⁻ y in T, G y) := by
    rw [← lintegral_indicator hT,
      ← layer_ray_transport_integral (PParabolic.HilbertVec.ofVec x) e hg c hmap _ (hG.indicator hT)]
    apply lintegral_mono
    intro z
    change (Ioc (0 : ℝ) a).indicator (fun t => G (R (z.1, t))) z.2 ≤ T.indicator G (R z)
    by_cases hz : z.2 ∈ Ioc (0 : ℝ) a
    · rw [indicator_of_mem hz]
      by_cases hgrad : PParabolic.FunctionSpaces.smoothSpatialGradient phi (R z) = 0
      · simp only [G, hgrad, enorm_zero, ENNReal.zero_rpow_of_pos p.pos, zero_le]
      · have hloc := hs (layer_gradient_support phi hgrad)
        have ht : R z ∈ T := layer_graph_collar he g hchart z.1 hz.1 hz.2 ha hloc
        rw [indicator_of_mem ht]
    · rw [indicator_of_notMem hz]
      exact zero_le
  have hsfull : tsupport phi ⊆ {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r} := by
    intro y hy
    have h : ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r / 2 := hs hy
    have hr : 0 < r := by linarith only [h, norm_nonneg (PParabolic.HilbertVec.ofVec (y - x))]
    exact h.trans (by linarith only [hr])
  have hb := layer_boundary_graph_moment hn p he hg hchart hphi.continuous hsfull
  apply (hleft.trans (layer_band_ray_moment p (PParabolic.HilbertVec.ofVec x) he hg ha0 hphi hc)).trans
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p.val - 1)) *
        (ENNReal.ofReal a * (((2 : ℝ≥0∞) ^ ((n : ℝ) - 1)) *
          (∫⁻ ξ : PParabolic.HilbertVec n, ‖phi ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) +
         (ENNReal.ofReal a) ^ p.val * ((c : ℝ≥0∞) * ∫⁻ y in T, G y)) :=
      mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hb) (mul_le_mul' le_rfl hright))
    _ = _ := by simp only [mul_assoc, T, G]

private theorem layer_cancel_transport (c : NNReal) (hc : 0 < c)
    (k a h I B W : ℝ≥0∞) (p : ℝ)
    (hbound : (c : ℝ≥0∞) * I ≤ k * (a * h * B + a ^ p * (c : ℝ≥0∞) * W)) :
    I ≤ (k * a * h / (c : ℝ≥0∞)) * B + k * a ^ p * W := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hh := mul_le_mul' (le_refl (c : ℝ≥0∞)⁻¹) hbound
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul] at hh
  apply hh.trans_eq
  rw [mul_add, mul_add]
  congr 1
  · rw [div_eq_mul_inv]
    ac_rfl
  · calc
      _ = ((c : ℝ≥0∞)⁻¹ * c) * (k * a ^ p * W) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul]

private theorem layer_chart_local_bound {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D)
    {x : PParabolic.Space n} {r : ℝ} (hr : 0 < r) {e : PParabolic.HilbertVec n} (he : ‖e‖ = 1)
    {K : NNReal} {g : PParabolic.HilbertVec n → ℝ} (hg : LipschitzWith K g)
    (hchart : ∀ y : PParabolic.Space n, ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r →
      (y ∈ D ↔ g (PParabolic.Analysis.Internal.tangentialPart e (PParabolic.HilbertVec.ofVec (y - x))) <
        inner ℝ e (PParabolic.HilbertVec.ofVec (y - x)))) :
    ∃ C : ℝ, 0 < C ∧ ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ delta : ℝ, 0 < delta → delta < delta0 →
      ∀ (phi : PParabolic.Space n → ℝ) (_hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
        (_hc : HasCompactSupport phi),
      tsupport phi ⊆ {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r / 2} →
      (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ delta}, ‖phi y‖ₑ ^ p.val) ≤
        ENNReal.ofReal C * (ENNReal.ofReal delta *
          (∫⁻ ξ : PParabolic.HilbertVec n, ‖phi ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) +
          (ENNReal.ofReal delta) ^ p.val *
            (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ C * delta},
              ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val)) := by
  let A : ℝ := (1 + 2 * (K : ℝ)) * (‖PParabolic.HilbertVec.ofVecL n‖ + 1)
  let M : ℝ := ‖(PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap‖ + 1
  let k : ℝ := (2 : ℝ) ^ (p.val - 1)
  let h : ℝ := (2 : ℝ) ^ ((n : ℝ) - 1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hk : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
  have hh : 0 < h := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨c, hcpos, hmap, _⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.graphRayMap_map_measure (PParabolic.HilbertVec.ofVec x) e he hg
  have hcR : 0 < (c : ℝ) := hcpos
  let alpha : ℝ := k * A * h / (c : ℝ)
  let beta : ℝ := k * A ^ p.val
  let C : ℝ := 1 + M * A + alpha + beta
  have halpha : 0 < alpha := div_pos (mul_pos (mul_pos hk hA) hh) hcR
  have hbeta : 0 < beta := mul_pos hk (Real.rpow_pos_of_pos hA _)
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : M * A ≤ C := by dsimp only [C]; linarith only [halpha, hbeta]
  have halphaC : alpha ≤ C := by dsimp only [C]; nlinarith only [mul_pos hM hA, hbeta]
  have hbetaC : beta ≤ C := by dsimp only [C]; nlinarith only [mul_pos hM hA, halpha]
  refine ⟨C, hC, (r / 2) / A, div_pos (half_pos hr) hA, ?_⟩
  intro delta hdelta hdelt phi hphi hc hs
  have ha : A * delta < r / 2 := by
    have h := (lt_div_iff₀ hA).mp hdelt
    simpa only [mul_comm delta A] using h
  have hLA : ‖PParabolic.HilbertVec.ofVecL n‖ + 1 ≤ A := by
    dsimp only [A]
    have hL : 0 ≤ ‖PParabolic.HilbertVec.ofVecL n‖ + 1 := by positivity
    nlinarith only [NNReal.coe_nonneg K, hL]
  have hsmall : (‖PParabolic.HilbertVec.ofVecL n‖ + 1) * delta < r / 2 :=
    (mul_le_mul_of_nonneg_right hLA hdelta.le).trans_lt ha
  have hband := layer_chart_band_bound hn p hDopen hDbdd he hg hchart c hmap hdelta
    hsmall (le_refl (A * delta)) ha hphi hc hs
  have hnorm := layer_cancel_transport c hcpos _ _ _ _ _ _ p.val hband
  have hcoeH : (2 : ℝ≥0∞) ^ ((n : ℝ) - 1) = ENNReal.ofReal h := by
    dsimp only [h]
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega)))]
    norm_num
  have halphaE : ENNReal.ofReal alpha =
      ENNReal.ofReal k * ENNReal.ofReal A * ENNReal.ofReal h / (c : ℝ≥0∞) := by
    dsimp only [alpha]
    rw [ENNReal.ofReal_div_of_pos hcR,
      ENNReal.ofReal_mul (mul_pos hk hA).le, ENNReal.ofReal_mul hk.le]
    rw [ENNReal.ofReal_coe_nnreal]
  have hbetaE : ENNReal.ofReal beta = ENNReal.ofReal k * (ENNReal.ofReal A) ^ p.val := by
    dsimp only [beta]
    rw [ENNReal.ofReal_mul hk.le, ENNReal.ofReal_rpow_of_nonneg hA.le p.pos.le]
  rw [hcoeH, ENNReal.ofReal_mul hA.le, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le] at hnorm
  have hbound : (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ delta}, ‖phi y‖ₑ ^ p.val) ≤
      ENNReal.ofReal alpha * ENNReal.ofReal delta *
        (∫⁻ ξ : PParabolic.HilbertVec n, ‖phi ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) +
      ENNReal.ofReal beta * (ENNReal.ofReal delta) ^ p.val *
        (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ M * (A * delta)},
          ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val) := by
    apply hnorm.trans_eq
    rw [halphaE, hbetaE, div_eq_mul_inv, div_eq_mul_inv]
    dsimp only [k, M]
    ring
  apply hbound.trans
  rw [mul_add]
  simp only [← mul_assoc]
  apply add_le_add
  · exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal halphaC) le_rfl) le_rfl
  · apply mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hbetaC) le_rfl)
    apply lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
    intro y hy
    refine ⟨hy.1, hy.2.trans ?_⟩
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hBC hdelta.le

private theorem layer_local_patch {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) {x : PParabolic.Space n} (hx : x ∈ closure D) :
    ∃ U : Set (PParabolic.Space n), IsOpen U ∧ Bornology.IsBounded U ∧ x ∈ U ∧
    ∃ C : ℝ, 0 < C ∧ ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ delta : ℝ, 0 < delta → delta < delta0 →
      ∀ (phi : PParabolic.Space n → ℝ) (_hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
        (_hc : HasCompactSupport phi), tsupport phi ⊆ U →
      (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ delta}, ‖phi y‖ₑ ^ p.val) ≤
        ENNReal.ofReal C * (ENNReal.ofReal delta *
          (∫⁻ ξ : PParabolic.HilbertVec n, ‖phi ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) +
          (ENNReal.ofReal delta) ^ p.val *
            (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ C * delta},
              ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val)) := by
  by_cases hxD : x ∈ D
  · obtain ⟨rho, hrho, hdepth⟩ := layer_interior_ball_depth hn hDopen hDbdd hxD
    refine ⟨Metric.ball x rho, Metric.isOpen_ball, Metric.isBounded_ball,
      Metric.mem_ball_self hrho, 1, zero_lt_one, rho, hrho, ?_⟩
    intro delta _ hd phi hphi _ hs
    have hz : (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ delta}, ‖phi y‖ₑ ^ p.val) = 0 := by
      apply (setLIntegral_eq_zero_iff
        (hDopen.measurableSet.inter (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet)
        (hphi.continuous.measurable.enorm.pow_const p.val)).mpr
      apply ae_of_all
      intro y hy
      have hphi0 : phi y = 0 := by
        by_contra hne
        have h := hdepth y (hs (subset_tsupport phi hne))
        exact (lt_of_lt_of_le (hd.trans h) hy.2).false
      simp only [hphi0, enorm_zero, ENNReal.zero_rpow_of_pos p.pos]
    rw [hz]
    exact zero_le
  · have hxf : x ∈ frontier D := by
      rw [frontier, hDopen.interior_eq]
      exact ⟨hx, hxD⟩
    obtain ⟨r, hr, e, he, K, g, hg, _hg0, hchart⟩ := hDlip x hxf
    let U : Set (PParabolic.Space n) := {y | ‖PParabolic.HilbertVec.ofVec (y - x)‖ < r / 2}
    have ho : IsOpen U := isOpen_lt
      (((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm)
      continuous_const
    have hb : Bornology.IsBounded U := by
      have hs : U ⊆ (fun z : PParabolic.HilbertVec n => x + z.toVec) '' Metric.closedBall 0 (r / 2) := by
        intro y hy
        refine ⟨PParabolic.HilbertVec.ofVec (y - x), ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact hy.le
        · change x + (PParabolic.HilbertVec.ofVec (y - x)).toVec = y
          rw [PParabolic.HilbertVec.toVec_ofVec]
          abel
      exact ((isCompact_closedBall (0 : PParabolic.HilbertVec n) (r / 2)).image
        (continuous_const.add (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous)).isBounded.subset hs
    have hxin : x ∈ U := by
      change ‖(PParabolic.HilbertVec.ofVecL n) (x - x)‖ < r / 2
      simpa only [sub_self, map_zero, norm_zero] using half_pos hr
    exact ⟨U, ho, hb, hxin, layer_chart_local_bound hn p hDopen hDbdd hr he hg hchart⟩

private theorem layer_finite_power {ι : Type*} [Fintype ι] (p : PParabolic.Exponent)
    (f : ι → ℝ) :
    ‖∑ i, f i‖ₑ ^ p.val ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (p.val - 1)) * ∑ i, ‖f i‖ₑ ^ p.val := by
  have hsum := ENNReal.rpow_sum_le_const_mul_sum_rpow
    (Finset.univ : Finset ι) (fun i => ‖f i‖ₑ) p.one_lt.le
  have hcard : (Fintype.card ι : ℝ≥0∞) ^ (p.val - 1) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) ^ (p.val - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg (Fintype.card ι)) (sub_nonneg.mpr p.one_lt.le),
      ENNReal.ofReal_natCast]
  exact (ENNReal.rpow_le_rpow (enorm_sum_le _ _) p.pos.le).trans (by
    simpa only [Finset.card_univ, hcard] using hsum)

private theorem layer_cutoff_moments {n : ℕ} (p : PParabolic.Exponent) (chi : PParabolic.Space n → ℝ)
    (hchi : ContDiff ℝ (⊤ : ℕ∞) chi) (hcchi : HasCompactSupport chi) :
    ∃ B : ℝ, 0 < B ∧ ∀ (phi : PParabolic.Space n → ℝ) (_hphi : ContDiff ℝ (⊤ : ℕ∞) phi) (y : PParabolic.Space n),
      (‖chi y * phi y‖ₑ ^ p.val ≤ ENNReal.ofReal B * ‖phi y‖ₑ ^ p.val) ∧
      (‖PParabolic.FunctionSpaces.smoothSpatialGradient (chi * phi) y‖ₑ ^ p.val ≤ ENNReal.ofReal B *
        (‖phi y‖ₑ ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val)) := by
  have hgcont : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient chi) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_pi fun i =>
      (hchi.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hgc : HasCompactSupport (PParabolic.FunctionSpaces.smoothSpatialGradient chi) := by
    change HasCompactSupport ((fun L : PParabolic.Space n →L[ℝ] ℝ =>
      PParabolic.HilbertVec.ofVec (fun i => L (PParabolic.FunctionSpaces.Internal.basisVec i))) ∘ fderiv ℝ chi)
    apply (hcchi.fderiv (𝕜 := ℝ)).comp_left
    apply PiLp.ext
    intro i
    rfl
  obtain ⟨A, hA⟩ := hcchi.exists_bound_of_continuous hchi.continuous
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hgcont
  let M : ℝ := max A 0 + max B 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hAM : A ≤ M := by dsimp [M]; linarith only [le_max_left A 0, le_max_right B 0]
  have hBM : B ≤ M := by dsimp [M]; linarith only [le_max_left B 0, le_max_right A 0]
  let Q : ℝ := 1 + M ^ p.val + M ^ p.val * (2 : ℝ) ^ (p.val - 1)
  have hMp : 0 < M ^ p.val := Real.rpow_pos_of_pos hM _
  have hk : 0 < (2 : ℝ) ^ (p.val - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hMQ : M ^ p.val ≤ Q := by dsimp only [Q]; nlinarith only [hMp, hk]
  have hMkQ : M ^ p.val * (2 : ℝ) ^ (p.val - 1) ≤ Q := by
    dsimp only [Q]; linarith only [hMp]
  refine ⟨Q, hQ, ?_⟩
  intro phi hphi y
  have hpowers (b : ℝ) : ENNReal.ofReal (|b| ^ p.val) = ‖b‖ₑ ^ p.val := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg b) p.pos.le, ← Real.norm_eq_abs, ofReal_norm]
  constructor
  · have hval : |chi y * phi y| ^ p.val ≤ Q * |phi y| ^ p.val := by
      calc
        _ ≤ (M * |phi y|) ^ p.val := Real.rpow_le_rpow (abs_nonneg _) (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (by simpa only [← Real.norm_eq_abs] using (hA y).trans hAM) (abs_nonneg _)) p.pos.le
        _ = M ^ p.val * |phi y| ^ p.val := Real.mul_rpow hM.le (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hMQ (Real.rpow_nonneg (abs_nonneg _) _)
    have h := ENNReal.ofReal_le_ofReal hval
    rw [ENNReal.ofReal_mul hQ.le, hpowers, hpowers] at h
    exact h
  · have heq : PParabolic.FunctionSpaces.smoothSpatialGradient (chi * phi) y =
        chi y • PParabolic.FunctionSpaces.smoothSpatialGradient phi y + phi y • PParabolic.FunctionSpaces.smoothSpatialGradient chi y := by
      apply PiLp.ext
      intro i
      simp only [PParabolic.FunctionSpaces.smoothSpatialGradient, PParabolic.HilbertVec.ofVec, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [fderiv_mul (hchi.differentiable (by simp)).differentiableAt
        (hphi.differentiable (by simp)).differentiableAt]
      rfl
    have hnorm : ‖PParabolic.FunctionSpaces.smoothSpatialGradient (chi * phi) y‖ ≤
        M * (|phi y| + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖) := by
      rw [heq]
      calc
        _ ≤ ‖chi y • PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ + ‖phi y • PParabolic.FunctionSpaces.smoothSpatialGradient chi y‖ := norm_add_le _ _
        _ = |chi y| * ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ + |phi y| * ‖PParabolic.FunctionSpaces.smoothSpatialGradient chi y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ M * ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ + |phi y| * M :=
          add_le_add (mul_le_mul_of_nonneg_right (by simpa only [← Real.norm_eq_abs] using (hA y).trans hAM) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left ((hB y).trans hBM) (abs_nonneg _))
        _ = _ := by ring
    have hreal : ‖PParabolic.FunctionSpaces.smoothSpatialGradient (chi * phi) y‖ ^ p.val ≤
        Q * (|phi y| ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ ^ p.val) := by
      calc
        _ ≤ (M * (|phi y| + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖)) ^ p.val :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm p.pos.le
        _ = M ^ p.val * (|phi y| + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖) ^ p.val :=
          Real.mul_rpow hM.le (by positivity)
        _ ≤ M ^ p.val * ((2 : ℝ) ^ (p.val - 1) * (|phi y| ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ ^ p.val)) :=
          mul_le_mul_of_nonneg_left (layer_add_power p (abs_nonneg _) (norm_nonneg _)) hMp.le
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hMkQ (by positivity)
    have h := ENNReal.ofReal_le_ofReal hreal
    have hadd : ENNReal.ofReal (|phi y| ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ ^ p.val) =
        ENNReal.ofReal (|phi y| ^ p.val) + ENNReal.ofReal (‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ ^ p.val) :=
      ENNReal.ofReal_add (by positivity) (by positivity)
    rw [ENNReal.ofReal_mul hQ.le, hadd, hpowers,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient (chi * phi) y)) p.pos.le,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (PParabolic.FunctionSpaces.smoothSpatialGradient phi y)) p.pos.le,
      ofReal_norm, ofReal_norm] at h
    exact h

private theorem layer_global_enorm {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ delta : ℝ, 0 < delta → delta < delta0 →
      ∀ (phi : PParabolic.Space n → ℝ) (_hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
        (_hcphi : HasCompactSupport phi),
      (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ delta}, ‖phi y‖ₑ ^ p.val) ≤
        ENNReal.ofReal C * (ENNReal.ofReal delta *
          (∫⁻ ξ : PParabolic.HilbertVec n, ‖phi ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) +
          (ENNReal.ofReal delta) ^ p.val *
            (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ C * delta},
              ‖phi y‖ₑ ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val)) := by
  classical
  choose U ho hb hx A hA d hd hlocal using
    (fun a : closure D => layer_local_patch hn p hDopen hDbdd hDlip a.property)
  have hcover : closure D ⊆ ⋃ a, U a := by
    intro x hxD
    exact mem_iUnion.mpr ⟨⟨x, hxD⟩, hx ⟨x, hxD⟩⟩
  obtain ⟨J, hJ⟩ := hDbdd.isCompact_closure.elim_finite_subcover U ho hcover
  have hcoverJ : closure D ⊆ ⋃ j : J, U j.val := by
    intro x hxD
    obtain ⟨a, haJ, hax⟩ := mem_iUnion₂.mp (hJ hxD)
    exact mem_iUnion.mpr ⟨⟨a, haJ⟩, hax⟩
  obtain ⟨chi, hchi, hcchi, hsupport, _hchibounds, hsum⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_finite_smooth_partition
    hDbdd.isCompact_closure (fun j : J => U j.val) (fun j => ho j.val) (fun j => hb j.val) hcoverJ
  choose B hB hcut using (fun j : J => layer_cutoff_moments p (chi j) (hchi j) (hcchi j))
  let R : ℝ := (Fintype.card J : ℝ) ^ (p.val - 1)
  have hR : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let E : ℝ := ∑ j : J, A j.val * B j
  have hE : 0 ≤ E := Finset.sum_nonneg (fun j _ => (mul_pos (hA j.val) (hB j)).le)
  let C : ℝ := 1 + (∑ j : J, A j.val) + R * E
  have hsumA : 0 ≤ ∑ j : J, A j.val := Finset.sum_nonneg (fun j _ => (hA j.val).le)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hAC (j : J) : A j.val ≤ C := by
    have hh := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset J)) => (hA i.val).le)
      (Finset.mem_univ j)
    dsimp only [C]
    nlinarith only [hh, mul_nonneg hR hE]
  have hRC : R * E ≤ C := by dsimp only [C]; linarith only [hsumA]
  let delta0 : ℝ := 1 / (1 + ∑ j : J, 1 / d j.val)
  have hinvsum : 0 ≤ ∑ j : J, 1 / d j.val :=
    Finset.sum_nonneg (fun j _ => (one_div_pos.mpr (hd j.val)).le)
  have hdelta0 : 0 < delta0 := one_div_pos.mpr (by linarith only [hinvsum])
  have hdelta0_le (j : J) : delta0 ≤ d j.val := by
    apply (one_div_le (by linarith only [hinvsum] : 0 < 1 + ∑ j : J, 1 / d j.val) (hd j.val)).mpr
    have hh := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset J)) =>
      (one_div_pos.mpr (hd i.val)).le) (Finset.mem_univ j)
    linarith only [hh]
  refine ⟨C, hC, delta0, hdelta0, ?_⟩
  intro delta hdelta hdelt phi hphi hcphi
  let S : Set (PParabolic.Space n) := {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ delta}
  let T : Set (PParabolic.Space n) := {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ C * delta}
  let V : ℝ≥0∞ := ∫⁻ ξ : PParabolic.HilbertVec n, ‖phi ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D
  let W : ℝ≥0∞ := ∫⁻ y : PParabolic.Space n in T, ‖phi y‖ₑ ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val
  let L : J → ℝ≥0∞ := fun j => ∫⁻ y : PParabolic.Space n in S, ‖chi j y * phi y‖ₑ ^ p.val
  have hS : MeasurableSet S := hDopen.measurableSet.inter
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have hsplit : (∫⁻ y : PParabolic.Space n in S, ‖phi y‖ₑ ^ p.val) ≤ ENNReal.ofReal R * ∑ j, L j := by
    calc
      _ ≤ ∫⁻ y : PParabolic.Space n in S, ENNReal.ofReal R * ∑ j : J, ‖chi j y * phi y‖ₑ ^ p.val := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with y hy
        have hid : (∑ j : J, chi j y * phi y) = phi y := by
          rw [← Finset.sum_mul, hsum y (subset_closure hy.1), one_mul]
        simpa only [hid, R] using layer_finite_power p (fun j : J => chi j y * phi y)
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_finsetSum Finset.univ
          (fun j _ => ((hchi j).continuous.mul hphi.continuous).measurable.enorm.pow_const _)
  have hLj (j : J) : L j ≤ ENNReal.ofReal (A j.val * B j) *
      (ENNReal.ofReal delta * V + (ENNReal.ofReal delta) ^ p.val * W) := by
    have hsupportj : tsupport (chi j * phi) ⊆ U j.val :=
      tsupport_mul_subset_left.trans (hsupport j)
    have hl := hlocal j.val delta hdelta (hdelt.trans_le (hdelta0_le j))
      (chi j * phi) ((hchi j).mul hphi) (hcchi j).mul_right hsupportj
    have hv : (∫⁻ ξ : PParabolic.HilbertVec n, ‖(chi j * phi) ξ.toVec‖ₑ ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ≤
        ENNReal.ofReal (B j) * V := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono (fun ξ => (hcut j phi hphi ξ.toVec).1)
    have hw : (∫⁻ y : PParabolic.Space n in {y | y ∈ D ∧ Metric.infDist y Dᶜ ≤ A j.val * delta},
        ‖PParabolic.FunctionSpaces.smoothSpatialGradient (chi j * phi) y‖ₑ ^ p.val) ≤ ENNReal.ofReal (B j) * W := by
      apply (lintegral_mono (fun y => (hcut j phi hphi y).2)).trans
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply mul_le_mul' le_rfl
      apply lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
      intro y hy
      exact ⟨hy.1, hy.2.trans (mul_le_mul_of_nonneg_right (hAC j) hdelta.le)⟩
    apply hl.trans
    calc
      _ ≤ ENNReal.ofReal (A j.val) *
          (ENNReal.ofReal delta * (ENNReal.ofReal (B j) * V) +
           (ENNReal.ofReal delta) ^ p.val * (ENNReal.ofReal (B j) * W)) :=
        mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hv) (mul_le_mul' le_rfl hw))
      _ = _ := by rw [ENNReal.ofReal_mul (hA j.val).le]; ring
  apply hsplit.trans
  calc
    _ ≤ ENNReal.ofReal R * ∑ j : J, ENNReal.ofReal (A j.val * B j) *
        (ENNReal.ofReal delta * V + (ENNReal.ofReal delta) ^ p.val * W) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hLj j)
    _ = ENNReal.ofReal (R * E) *
        (ENNReal.ofReal delta * V + (ENNReal.ofReal delta) ^ p.val * W) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
        (fun j (_ : j ∈ (Finset.univ : Finset J)) => (mul_pos (hA j.val) (hB j)).le),
        ENNReal.ofReal_mul hR, mul_assoc]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hRC) le_rfl

/-- A shrinking layer in the actual coordinate metric, with constants independent of delta and phi. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_boundary_layer_moment_estimate {n : ℕ} (hn : 2 ≤ n)
    {D : Set (PParabolic.Space n)} (hDopen : IsOpen D) (hDbdd : Bornology.IsBounded D)
    (hDlip : PParabolic.Analysis.HasLipschitzBoundary D) (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ delta : ℝ, 0 < delta → delta < delta0 →
      ∀ (phi : PParabolic.Space n → ℝ) (_hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
        (_hcphi : HasCompactSupport phi),
        (∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ delta}, |phi x| ^ p.val) ≤
          C * (delta * (∫ ξ : PParabolic.HilbertVec n, |phi ξ.toVec| ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) +
            delta ^ p.val * (∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C * delta},
              |phi x| ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ^ p.val)) := by
  obtain ⟨C, hC, delta0, hdelta0, hbound⟩ := Wiener.BoundaryTrace.layer_global_enorm hn hDopen hDbdd hDlip p
  refine ⟨C, hC, delta0, hdelta0, ?_⟩
  intro delta hdelta hdelta_small phi hphi hcphi
  have hfinite : IsFiniteMeasure (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) := ⟨by
    change (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict
      (PParabolic.HilbertVec.ofVec '' frontier D) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact PParabolic.FunctionSpaces.Internal.BoundaryTrace.hausdorffMeasure_frontier_lt_top hn hDopen hDbdd hDlip⟩
  let _ := hfinite
  have hfi : Integrable (fun y : PParabolic.Space n => |phi y| ^ p.val) :=
    ((hphi.continuous.abs.rpow_const (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
      (hcphi.comp_left (g := fun b : ℝ => |b| ^ p.val) (by simp [p.pos.ne'])))
  have hgc : Continuous (PParabolic.FunctionSpaces.smoothSpatialGradient phi) :=
    (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_pi fun i =>
      (hphi.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hgs : HasCompactSupport (PParabolic.FunctionSpaces.smoothSpatialGradient phi) := by
    change HasCompactSupport ((fun L : PParabolic.Space n →L[ℝ] ℝ =>
      PParabolic.HilbertVec.ofVec (fun i => L (PParabolic.FunctionSpaces.Internal.basisVec i))) ∘ fderiv ℝ phi)
    apply (hcphi.fderiv (𝕜 := ℝ)).comp_left
    apply PiLp.ext
    intro i
    rfl
  have hgi : Integrable (fun y : PParabolic.Space n => ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ ^ p.val) :=
    (hgc.norm.rpow_const (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
      (hgs.comp_left (g := fun z : PParabolic.HilbertVec n => ‖z‖ ^ p.val) (by simp [p.pos.ne']))
  have hbcont : Continuous (fun ξ : PParabolic.HilbertVec n => phi ξ.toVec) :=
    hphi.continuous.comp (PParabolic.HilbertVec.continuousLinearEquivVec n).continuous
  have hbcompact : HasCompactSupport (fun ξ : PParabolic.HilbertVec n => phi ξ.toVec) :=
    hcphi.comp_isClosedEmbedding (PParabolic.HilbertVec.continuousLinearEquivVec n).toHomeomorph.isClosedEmbedding
  have hbi : Integrable (fun ξ : PParabolic.HilbertVec n => |phi ξ.toVec| ^ p.val) (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) :=
    (hbcont.abs.rpow_const (fun _ => Or.inr p.pos.le)).integrable_of_hasCompactSupport
      (hbcompact.comp_left (g := fun b : ℝ => |b| ^ p.val) (by simp [p.pos.ne']))
  have hpowers (b : ℝ) : ENNReal.ofReal (|b| ^ p.val) = ‖b‖ₑ ^ p.val := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg b) p.pos.le, ← Real.norm_eq_abs, ofReal_norm]
  have hgpowers (v : PParabolic.HilbertVec n) : ENNReal.ofReal (‖v‖ ^ p.val) = ‖v‖ₑ ^ p.val := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) p.pos.le, ofReal_norm]
  have hsum (y : PParabolic.Space n) :
      ENNReal.ofReal (|phi y| ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ ^ p.val) =
        ‖phi y‖ₑ ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi y‖ₑ ^ p.val := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), hpowers, hgpowers]
  have hleft := ofReal_integral_eq_lintegral_ofReal
    (hfi.integrableOn (s := {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ delta}))
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp only [hpowers] at hleft
  have hboundary := ofReal_integral_eq_lintegral_ofReal hbi
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp only [hpowers] at hboundary
  have henergy := ofReal_integral_eq_lintegral_ofReal
    ((hfi.add hgi).integrableOn (s := {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C * delta}))
    (ae_of_all _ fun _ => add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  change ENNReal.ofReal (∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C * delta},
      |phi x| ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ^ p.val) =
      ∫⁻ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C * delta},
        ENNReal.ofReal (|phi x| ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ^ p.val) at henergy
  simp only [hsum] at henergy
  have hboundary_nonneg : 0 ≤ ∫ ξ : PParabolic.HilbertVec n, |phi ξ.toVec| ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have henergy_nonneg : 0 ≤ ∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C * delta},
      |phi x| ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ^ p.val :=
    integral_nonneg fun _ => add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le
    (add_nonneg (mul_nonneg hdelta.le hboundary_nonneg)
      (mul_nonneg (Real.rpow_nonneg hdelta.le _) henergy_nonneg)))).mp
  rw [ENNReal.ofReal_mul hC.le]
  have hadd : ENNReal.ofReal (delta * (∫ ξ : PParabolic.HilbertVec n, |phi ξ.toVec| ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) +
      delta ^ p.val * (∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C * delta},
        |phi x| ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ^ p.val)) =
      ENNReal.ofReal (delta * (∫ ξ : PParabolic.HilbertVec n, |phi ξ.toVec| ^ p.val ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) +
      ENNReal.ofReal (delta ^ p.val * (∫ x : PParabolic.Space n in {x | x ∈ D ∧ Metric.infDist x Dᶜ ≤ C * delta},
        |phi x| ^ p.val + ‖PParabolic.FunctionSpaces.smoothSpatialGradient phi x‖ ^ p.val)) :=
    ENNReal.ofReal_add (mul_nonneg hdelta.le hboundary_nonneg)
      (mul_nonneg (Real.rpow_nonneg hdelta.le _) henergy_nonneg)
  rw [hadd, ENNReal.ofReal_mul hdelta.le, ENNReal.ofReal_mul (Real.rpow_nonneg hdelta.le _),
    ← ENNReal.ofReal_rpow_of_nonneg hdelta.le p.pos.le, hleft, hboundary, henergy]
  exact hbound delta hdelta hdelta_small phi hphi hcphi

end Wiener.BoundaryTrace
