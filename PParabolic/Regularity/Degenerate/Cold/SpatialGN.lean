/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Regularity.Degenerate.Cold.ReverseHolderCutoffs
import PParabolic.Regularity.Moser.Degenerate.SourceSlices
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Spatial
import Mathlib.MeasureTheory.Integral.MeanInequalities
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldMoment" => (fun {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) (R S q : ℝ) =>
  ∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (v z)^q)

local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

local notation3 "coldRadius" => (fun (rho : ℝ) (M j : ℕ) =>
  2-(2-rho)*(1-(2 : ℝ)^(-(j : ℝ)))/(1-(2 : ℝ)^(-(M : ℝ)-1)))

/- The transformed powers and their two identities. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_power_parameters (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (epsilon : ℝ)
    (he0 : -1 < epsilon) (he1 : epsilon < 0) :
    let alpha := p.val-1+epsilon
    let kappa := 1+p.val*(1+epsilon)/((n : ℝ)*alpha)
    let beta := p.val*alpha/(1+epsilon)
    let d := p.val*(1+epsilon)/alpha
    0 < alpha ∧ 1 < beta/p.val ∧ 0 < d ∧ d < 2 ∧
    (alpha/p.val)*d = 1+epsilon ∧ (beta/p.val)*d = p.val ∧
    (alpha/p.val)*(kappa-1)*(n : ℝ) = 1+epsilon ∧
    (beta/p.val)*(kappa-1)*(n : ℝ) = p.val ∧
    kappa*alpha = p.val-1+p.val/n+(1+p.val/n)*epsilon ∧
    kappa*p.val = p.val+p.val*d/n := by
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hp0 : p.val ≠ 0 := p.pos.ne'
  have ha : 0 < p.val-1+epsilon := by linarith only [hp,he0]
  have he : 0 < 1+epsilon := by linarith only [he0]
  have hb : 1 < (p.val*(p.val-1+epsilon)/(1+epsilon))/p.val := by
    have heq : (p.val*(p.val-1+epsilon)/(1+epsilon))/p.val =
        (p.val-1+epsilon)/(1+epsilon) := by field_simp
    rw [heq]
    apply (one_lt_div he).2
    linarith only [hp]
  have hd : 0 < p.val*(1+epsilon)/(p.val-1+epsilon) :=
    div_pos (mul_pos p.pos he) ha
  have hd2 : p.val*(1+epsilon)/(p.val-1+epsilon) < 2 := by
    apply (div_lt_iff₀ ha).2
    have hprod : 0 < (p.val-2)*(1-epsilon) :=
      mul_pos (by linarith only [hp]) (by linarith only [he1])
    nlinarith only [hprod]
  refine ⟨ha,hb,hd,hd2,?_,?_,?_,?_,?_,?_⟩ <;>
    field_simp [hp0,ha.ne',he.ne',hn0] <;> ring

/- The lower spatial moment is exactly the energy time factor. -/
private theorem cold_transformed_lower_power (p : PParabolic.Exponent) (hp : 2 < p.val)
    (epsilon : ℝ) (he0 : -1 < epsilon) (v phi : ℝ)
    (hv : 0 ≤ v) (hphi : 0 ≤ phi) :
    let alpha := p.val-1+epsilon
    let beta := p.val*alpha/(1+epsilon)
    let d := p.val*(1+epsilon)/alpha
    (v^(alpha/p.val)*phi^(beta/p.val))^d = v^(1+epsilon)*phi^p.val := by
  dsimp only
  have ha : p.val-1+epsilon ≠ 0 := ne_of_gt (by linarith only [hp,he0])
  have he : 1+epsilon ≠ 0 := ne_of_gt (by linarith only [he0])
  rw [Real.mul_rpow (Real.rpow_nonneg hv _) (Real.rpow_nonneg hphi _),
    ← Real.rpow_mul hv, ← Real.rpow_mul hphi]
  congr 1 <;> congr 1 <;> field_simp [p.pos.ne',ha,he]

/- On the inner cylinder the cutoff disappears. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_inner_power (p : PParabolic.Exponent) (alpha beta kappa v phi : ℝ)
    (hv : 0 ≤ v) (hphi : phi = 1) :
    (v^(alpha/p.val)*phi^(beta/p.val))^(kappa*p.val) = v^(kappa*alpha) := by
  rw [hphi,Real.one_rpow,mul_one,← Real.rpow_mul hv]
  congr 1
  field_simp [p.pos.ne']

/- Powers in the first term of the expanded gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_gradient_power (p : PParabolic.Exponent) (epsilon beta v phi : ℝ)
    (hp : 2 < p.val) (he0 : -1 < epsilon) (hv : 0 ≤ v) (hphi : 0 ≤ phi) :
    (((p.val-1+epsilon)/p.val)*v^((p.val-1+epsilon)/p.val-1)*phi^(beta/p.val))^p.val =
      ((p.val-1+epsilon)/p.val)^p.val*v^(epsilon-1)*phi^beta := by
  have ha : 0 ≤ (p.val-1+epsilon)/p.val :=
    (div_pos (by linarith only [hp,he0]) p.pos).le
  rw [Real.mul_rpow (mul_nonneg ha (Real.rpow_nonneg hv _)) (Real.rpow_nonneg hphi _),
    Real.mul_rpow ha (Real.rpow_nonneg hv _),← Real.rpow_mul hv,← Real.rpow_mul hphi]
  have heq : ((p.val-1+epsilon)/p.val-1)*p.val = epsilon-1 := by
    field_simp [p.pos.ne']
    ring
  have hb : beta/p.val*p.val = beta := div_mul_cancel₀ beta p.pos.ne'
  rw [heq,hb]

/- Powers in the cutoff term of the expanded gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_cutoff_gradient_power (p : PParabolic.Exponent)
    (alpha beta v phi : ℝ) (hbeta : 0 ≤ beta) (hv : 0 ≤ v) (hphi : 0 ≤ phi) :
    ((beta/p.val)*v^(alpha/p.val)*phi^(beta/p.val-1))^p.val =
      (beta/p.val)^p.val*v^alpha*phi^(beta-p.val) := by
  have hb : 0 ≤ beta/p.val := div_nonneg hbeta p.pos.le
  rw [Real.mul_rpow (mul_nonneg hb (Real.rpow_nonneg hv _)) (Real.rpow_nonneg hphi _),
    Real.mul_rpow hb (Real.rpow_nonneg hv _),← Real.rpow_mul hv,← Real.rpow_mul hphi]
  have ha : alpha/p.val*p.val = alpha := div_mul_cancel₀ alpha p.pos.ne'
  have heq : (beta/p.val-1)*p.val = beta-p.val := by
    field_simp [p.pos.ne']
  rw [ha,heq]

/- Cutoff geometry and exact transformed identities for the rescaled cylinder. -/
private theorem exists_cold_transformed_cutoff_data (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ rho : ℝ, 1 < rho → rho < 2 →
      ∀ (M j : ℕ), j ≤ M → ∀ epsilon : ℝ, -1 < epsilon → epsilon < 0 →
      let R := coldRadius rho M j
      let r := coldRadius rho M (j+1)
      let alpha := p.val-1+epsilon
      let kappa := 1+p.val*(1+epsilon)/((n : ℝ)*alpha)
      let beta := p.val*alpha/(1+epsilon)
      ∃ phi : PParabolic.Space n × ℝ → ℝ,
        (∃ K : ℝ≥0, LipschitzWith K phi) ∧
        (∀ z, 0 ≤ phi z ∧ phi z ≤ 1) ∧
        (∀ z ∈ PParabolic.euclideanBall r ×ˢ Ioo 0 (r^p.val), phi z = 1) ∧
        (∀ t ∈ Icc 0 (R^p.val), tsupport (fun x => phi (x,t)) ⊆ PParabolic.euclideanBall R) ∧
        (∀ x, phi (x,R^p.val) = 0) ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo 0 (R^p.val)),
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ C*(2 : ℝ)^(j : ℝ)/(2-rho) ∧
          max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) 0 ≤ C*(2 : ℝ)^((j : ℝ)*p.val)/(2-rho)^p.val) ∧
        (alpha/p.val)*(kappa-1)*(n : ℝ) = 1+epsilon ∧
        (beta/p.val)*(kappa-1)*(n : ℝ) = p.val := by
  obtain ⟨C,hC,hcut⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reverse_holder_cutoffs n hn p hp
  refine ⟨C,hC,?_⟩
  intro rho hrho hrho2 M j hj epsilon he0 he1
  dsimp only
  obtain ⟨phi,hl,h01,hi,hs,ht,hd⟩ := (hcut rho hrho hrho2 M).2.2 j hj
  obtain ⟨_,_,_,_,_,_,h1,h2,_,_⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_power_parameters n hn p hp epsilon he0 he1
  exact ⟨phi,hl,h01,hi,hs,ht,hd,h1,h2⟩

/- The raw open-cylinder carrier supplies the local-energy hypotheses. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_raw_supersolution_local_energy {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a b : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) v G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b v G where
  value_aestronglyMeasurable := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      using h.1.1
  gradient_aestronglyMeasurable := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      using h.1.2.1
  localEnergy := by
    intro U hU hUc hUD c d hac hcd hdb
    apply h.1.2.2 U hU hUc c d hcd
    intro z hz
    exact ⟨hUD hz.1, hac.trans_le hz.2.1, hz.2.2.trans_lt hdb⟩

/- The zero-trace slices and the full chain/product gradient.
The interior-window premises are used only in this helper, not added to the target. -/
private theorem cold_transformed_w10_slices {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) {D U : Set (PParabolic.Space n)} {t0 T a c L epsilon : ℝ}
    {v phi : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D t0 T v G)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (hta : t0 < a) (hac : a < c) (hcT : c < T)
    (he0 : -1 < epsilon) (he1 : epsilon < 0)
    (hrange : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t0 T, 1 ≤ v z ∧ v z ≤ L)
    (hphi : ContDiffOn ℝ (⊤ : ℕ∞) phi (univ ×ˢ Ioo a c))
    (hsphi : ∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ U)
    (hphi0 : ∀ x t, t ∈ Ioo a c → 0 ≤ phi (x,t)) :
    let alpha := p.val-1+epsilon
    let beta := p.val*alpha/(1+epsilon)
    ∀ᵐ t ∂volume.restrict (Ioo a c), ∃ u : PParabolic.FunctionSpaces.W10pFunction U p.q,
      (fun x => (v (x,t))^(alpha/p.val)*(phi (x,t))^(beta/p.val)) =ᵐ[volume.restrict U]
        u.toW1pFunction.toFun ∧
      (fun x => ((alpha/p.val)*(v (x,t))^(alpha/p.val-1)*(phi (x,t))^(beta/p.val)) • G (x,t) +
        ((beta/p.val)*(v (x,t))^(alpha/p.val)*(phi (x,t))^(beta/p.val-1)) •
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi (x,t)) =ᵐ[volume.restrict U]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) := by
  dsimp only
  obtain ⟨ha,hb,_,_,_,_,_,_,_,_⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_power_parameters n hn p hp epsilon he0 he1
  let bpower : PParabolic.Exponent := ⟨(p.val*(p.val-1+epsilon)/(1+epsilon))/p.val,hb⟩
  have hs := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_localized_power_slices hn p bpower h hU hUc hUD
    hta hac hcT (div_pos ha p.pos) hrange hphi hsphi hphi0
  filter_upwards [hs] with t ht
  obtain ⟨w,hwv,hwg⟩ := ht
  obtain ⟨u,huv,hug⟩ := w.toClass.property
  exact ⟨u,hwv.symm.trans huv,hwg.symm.trans hug⟩

/- Exact extended-norm form of the time moment, including cutoff zeros. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_lower_enorm (p : PParabolic.Exponent) (hp : 2 < p.val)
    (epsilon : ℝ) (he0 : -1 < epsilon) (v phi : ℝ)
    (hv : 0 ≤ v) (hphi : 0 ≤ phi) :
    let alpha := p.val-1+epsilon
    let beta := p.val*alpha/(1+epsilon)
    let d := p.val*(1+epsilon)/alpha
    ‖v^(alpha/p.val)*phi^(beta/p.val)‖ₑ^d =
      ENNReal.ofReal (v^(1+epsilon)*phi^p.val) := by
  dsimp only
  have hf : 0 ≤ v^((p.val-1+epsilon)/p.val)*
      phi^((p.val*(p.val-1+epsilon)/(1+epsilon))/p.val) :=
    mul_nonneg (Real.rpow_nonneg hv _) (Real.rpow_nonneg hphi _)
  have hd : 0 ≤ p.val*(1+epsilon)/(p.val-1+epsilon) :=
    (div_pos (mul_pos p.pos (by linarith only [he0]))
      (by linarith only [hp,he0])).le
  rw [Real.enorm_eq_ofReal hf,ENNReal.ofReal_rpow_of_nonneg hf hd]
  exact congrArg ENNReal.ofReal (Wiener.LocalEnergy.Degenerate.cold_transformed_lower_power p hp epsilon he0 v phi hv hphi)

/- A source-independent exponent decomposition for the all-p Sobolev route.
It uses W1,1 on f^a and Holder, and remains valid when p >= n. -/
private theorem cold_sobolev_interpolation_parameters (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (d : ℝ) (hd : 0 < d) :
    let m := p.val+p.val*d/n
    let a := m*((n:ℝ)-1)/n
    let theta := 1-p.val/((n:ℝ)*(p.val-1))
    1 < a ∧ 0 < theta ∧ theta < 1 ∧
    (a-1)*(p.val/(p.val-1)) = theta*m+(1-theta)*d ∧
    ((n:ℝ)-1)/n-theta*((p.val-1)/p.val) = 1/p.val ∧
    (1-theta)*((p.val-1)/p.val) = 1/(n:ℝ) := by
  dsimp only
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith only [hnR]
  have hpm : 0 < p.val-1 := by linarith only [hp]
  have htheta : p.val < (n:ℝ)*(p.val-1) := by
    have hm := mul_nonneg (by linarith only [hnR] : 0 ≤ (n:ℝ)-2) hpm.le
    nlinarith only [hm,hp]
  have ha0 : 1 < p.val*((n:ℝ)-1)/n := by
    apply (lt_div_iff₀ hn0).2
    nlinarith only [htheta]
  have ha : 1 < (p.val+p.val*d/n)*((n:ℝ)-1)/n := by
    have hnm : 0 ≤ (n:ℝ)-1 := by linarith only [hnR]
    have hadd : 0 ≤ (p.val*d/n)*((n:ℝ)-1)/n :=
      div_nonneg (mul_nonneg (div_nonneg (mul_nonneg p.pos.le hd.le) hn0.le) hnm) hn0.le
    rw [add_mul,add_div]
    exact ha0.trans_le (le_add_of_nonneg_right hadd)
  have ht0 : 0 < 1-p.val/((n:ℝ)*(p.val-1)) := by
    exact sub_pos.mpr ((div_lt_one (mul_pos hn0 hpm)).2 htheta)
  have ht1 : 1-p.val/((n:ℝ)*(p.val-1)) < 1 := by
    have hdiv : 0 < p.val/((n:ℝ)*(p.val-1)) := div_pos p.pos (mul_pos hn0 hpm)
    linarith only [hdiv]
  refine ⟨ha,ht0,ht1,?_,?_,?_⟩ <;>
    field_simp [hn0.ne',hpm.ne',p.pos.ne'] <;> ring




/- A bounded-domain zero-trace slice also has every lower finite Sobolev exponent.
This lets the all-p GN proof use its chosen subcritical gradient carrier. -/
private theorem cold_w10p_lower_exponent {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (p q : PParabolic.Exponent) (hqp : q.val ≤ p.val)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D q.q,
      w.toW1pFunction.toFun = u.toW1pFunction.toFun ∧
      w.toW1pFunction.grad = u.toW1pFunction.grad := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  have hqle : q.q ≤ p.q := by
    rw [PParabolic.Exponent.q, PParabolic.Exponent.q]
    exact ENNReal.ofReal_le_ofReal hqp
  have hpow : 0 ≤ 1/q.val-1/p.val :=
    sub_nonneg.mpr (one_div_le_one_div_of_le q.pos hqp)
  let K : ℝ≥0∞ := μ Set.univ ^ (1/q.val-1/p.val)
  have hKtop : K < ⊤ := by
    apply ENNReal.rpow_lt_top_of_nonneg hpow
    exact (measure_lt_top μ Set.univ).ne
  have hvalp : Tendsto
      (fun k => eLpNorm (fun x => u.approx k x-u.toW1pFunction.toFun x) p.q μ)
      atTop (𝓝 0) := by simpa only [μ] using u.tendsto_approx
  have hgradp (i : Fin n) : Tendsto
      (fun k => eLpNorm
        (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-u.toW1pFunction.grad x i)
        p.q μ) atTop (𝓝 0) := by simpa only [μ] using u.tendsto_approx_grad i
  have hvalUpper : Tendsto
      (fun k => eLpNorm (fun x => u.approx k x-u.toW1pFunction.toFun x) p.q μ * K)
      atTop (𝓝 0) := by
    have hm := ENNReal.Tendsto.mul hvalp (Or.inr (ne_of_lt hKtop))
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => K) atTop (𝓝 K)) (Or.inr (by simp))
    simpa only [zero_mul] using hm
  have hvalq : Tendsto
      (fun k => eLpNorm (fun x => u.approx k x-u.toW1pFunction.toFun x) q.q μ)
      atTop (𝓝 0) := by
    have hbound : ∀ᶠ k : ℕ in atTop,
        eLpNorm (fun x => u.approx k x-u.toW1pFunction.toFun x) q.q μ ≤
          eLpNorm (fun x => u.approx k x-u.toW1pFunction.toFun x) p.q μ * K := by
      filter_upwards with k
      have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqle
        ((u.approx_smooth k).continuous.aestronglyMeasurable.sub
          u.toW1pFunction.memLp.aestronglyMeasurable)
      change eLpNorm (u.approx k - u.toW1pFunction.toFun) q.q μ ≤
        eLpNorm (u.approx k - u.toW1pFunction.toFun) p.q μ * K
      have hexp : 1 / q.q.toReal - 1 / p.q.toReal = 1 / q.val - 1 / p.val := by
        simp [PParabolic.Exponent.q_toReal]
      simpa only [K, hexp] using hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvalUpper
      (Eventually.of_forall fun _ => bot_le) hbound
  have hgradUpper (i : Fin n) : Tendsto
      (fun k => eLpNorm
        (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-u.toW1pFunction.grad x i)
        p.q μ * K) atTop (𝓝 0) := by
    have hm := ENNReal.Tendsto.mul (hgradp i) (Or.inr (ne_of_lt hKtop))
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => K) atTop (𝓝 K)) (Or.inr (by simp))
    simpa only [zero_mul] using hm
  have hgradq (i : Fin n) : Tendsto
      (fun k => eLpNorm
        (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-u.toW1pFunction.grad x i)
        q.q μ) atTop (𝓝 0) := by
    have hbound : ∀ᶠ k : ℕ in atTop,
        eLpNorm
          (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-u.toW1pFunction.grad x i)
          q.q μ ≤
        eLpNorm
          (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-u.toW1pFunction.grad x i)
          p.q μ * K := by
      filter_upwards with k
      have hcont : Continuous
          (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
        ((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
      have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqle
        (hcont.aestronglyMeasurable.sub
          (u.toW1pFunction.gradMemLp i).aestronglyMeasurable)
      change eLpNorm
          ((fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) -
            (fun x => u.toW1pFunction.grad x i)) q.q μ ≤
        eLpNorm
          ((fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) -
            (fun x => u.toW1pFunction.grad x i)) p.q μ * K
      have hexp : 1 / q.q.toReal - 1 / p.q.toReal = 1 / q.val - 1 / p.val := by
        simp [PParabolic.Exponent.q_toReal]
      simpa only [K, hexp] using hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hgradUpper i)
      (Eventually.of_forall fun _ => bot_le) hbound
  have hlow (k : ℕ) : ∃ w : PParabolic.FunctionSpaces.W10pFunction D q.q,
      w.toW1pFunction.toFun = u.approx k ∧
      w.toW1pFunction.grad = fun x i => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    let f : PParabolic.FunctionSpaces.W1pFunction D q.q := {
      toFun := u.approx k
      grad := fun x i => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)
      memLp := ((u.approx_smooth k).continuous.memLp_of_hasCompactSupport
        (u.approx_hasCompactSupport k)).restrict D
      gradMemLp := by
        intro i
        have hcont : Continuous
            (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
          ((u.approx_smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
        exact (hcont.memLp_of_hasCompactSupport
          ((u.approx_hasCompactSupport k).fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i))).restrict D
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.hasWeakGradientOn_supportedSmooth
        (u.approx_smooth k) (u.approx_hasCompactSupport k) (u.approx_support_subset k) }
    have hzero : ∀ᵐ x ∂μ, x ∉ tsupport (u.approx k) → u.approx k x = 0 :=
      Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport hx
    obtain ⟨w, hw⟩ := PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support
      q hD (u.approx_hasCompactSupport k).isCompact
      (u.approx_support_subset k) f hzero
    exact ⟨w, by rw [hw], by rw [hw]⟩
  choose w hwval hwgrad using hlow
  have hwval' : Tendsto
      (fun k => eLpNorm
        (fun x => (w k).toW1pFunction.toFun x-u.toW1pFunction.toFun x) q.q μ)
      atTop (𝓝 0) := by
    apply hvalq.congr
    intro k
    exact eLpNorm_congr_ae ((EventuallyEq.of_eq (hwval k).symm).sub EventuallyEq.rfl)
  have hwgrad' : ∀ i : Fin n, Tendsto
      (fun k => eLpNorm
        (fun x => (w k).toW1pFunction.grad x i-u.toW1pFunction.grad x i) q.q μ)
      atTop (𝓝 0) := by
    intro i
    apply (hgradq i).congr
    intro k
    have heq : (fun x => (fderiv ℝ (u.approx k) x) (PParabolic.FunctionSpaces.Internal.basisVec i)-u.toW1pFunction.grad x i) =ᵐ[μ]
        (fun x => (w k).toW1pFunction.grad x i-u.toW1pFunction.grad x i) := by
      filter_upwards with x
      rw [← congrFun (congrFun (hwgrad k) x) i]
    exact eLpNorm_congr_ae heq
  obtain ⟨z, hzval, hzgrad⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto
    (p := q) (u := u.toW1pFunction.toFun) (Du := u.toW1pFunction.grad)
    ((u.toW1pFunction.memLp).mono_exponent hqle)
    (fun i => (u.toW1pFunction.gradMemLp i).mono_exponent hqle)
    (uSeq := w) hwval' hwgrad'
  exact ⟨z,hzval,hzgrad⟩

/- A bounded nonnegative slice may be raised to a power after lowering its
gradient exponent. The scalar composition remains an explicit Lipschitz
input, so this helper does not assume a power-chain regularity result. -/
private theorem cold_w10p_bounded_power_composition {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (p r : PParabolic.Exponent) (hrp : r.val ≤ p.val) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (F : ℝ → ℝ) (L : ℝ≥0) (hF : LipschitzWith L F) (hF0 : F 0 = 0)
    (a B : ℝ)
    (hFpow : ∀ t, 0 ≤ t → t ≤ B → F t = t^a)
    (hbound : ∀ᵐ x ∂volume.restrict D,
      0 ≤ u.toW1pFunction.toFun x ∧ u.toW1pFunction.toFun x ≤ B) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D r.q,
      w.toW1pFunction.toFun =ᵐ[volume.restrict D]
        (fun x => (u.toW1pFunction.toFun x)^a) ∧
      w.toW1pFunction.grad =
        (fun x i => deriv F (u.toW1pFunction.toFun x) * u.toW1pFunction.grad x i) := by
  obtain ⟨uR, huval, hugrad⟩ := cold_w10p_lower_exponent hD hDbounded p r hrp u
  obtain ⟨w, hwval, hwgrad⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_comp_lipschitz
    D hD hDbounded r uR F L hF hF0
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hbound] with x hx
    rw [hwval, huval]
    exact hFpow _ hx.1 hx.2
  · rw [hwgrad, huval, hugrad]

/- Choose a subcritical gradient exponent, valid even when p ≥ n. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gn_subcritical_exponent (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ r : ℝ, 1 < r ∧ r < p.val ∧ r < (n:ℝ) ∧
      r < p.val*(n:ℝ)/(p.val+(n:ℝ)) := by
  have hnR : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith only [hnR]
  have hpn : 0 < p.val+(n:ℝ) := by positivity
  have ht : 1 < p.val*(n:ℝ)/(p.val+(n:ℝ)) := by
    apply (lt_div_iff₀ hpn).2
    have hx := mul_nonneg (by linarith only [hp] : 0 ≤ p.val-2)
      (by linarith only [hnR] : 0 ≤ (n:ℝ)-2)
    nlinarith only [hx,hp,hnR]
  have htP : p.val*(n:ℝ)/(p.val+(n:ℝ)) < p.val := by
    apply (div_lt_iff₀ hpn).2
    nlinarith only [hn0,p.pos]
  have htN : p.val*(n:ℝ)/(p.val+(n:ℝ)) < (n:ℝ) := by
    apply (div_lt_iff₀ hpn).2
    nlinarith only [hn0,p.pos]
  let r : ℝ := (1+p.val*(n:ℝ)/(p.val+(n:ℝ)))/2
  have hr1 : 1 < r := by dsimp [r]; linarith only [ht]
  have hrP : r < p.val := by dsimp [r]; linarith only [htP,hp]
  have hrN : r < (n:ℝ) := by dsimp [r]; linarith only [htN,hnR]
  have hrT : r < p.val*(n:ℝ)/(p.val+(n:ℝ)) := by dsimp [r]; linarith only [ht]
  exact ⟨r,hr1,hrP,hrN,hrT⟩

/- Exact GN interpolation identities for any exponent chosen above. -/
private theorem cold_gn_subcritical_identities (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (r : ℝ)
    (hr1 : 1 < r) (hrP : r < p.val) (hrN : r < (n:ℝ))
    (hrT : r < p.val*(n:ℝ)/(p.val+(n:ℝ))) (d : ℝ) (hd : 0 < d) :
    let m := p.val+p.val*d/(n:ℝ)
    let q := r*(n:ℝ)/((n:ℝ)-r)
    let a := m/q
    let theta := (p.val*((n:ℝ)-r)-(n:ℝ)*r)/((n:ℝ)*(p.val-r))
    let h := (a-1)*r*p.val/(p.val-r)
    0 < theta ∧ theta < 1 ∧ 1 < a ∧ 0 < h ∧
      h = theta*m+(1-theta)*d ∧
      1/q-theta*(p.val-r)/(r*p.val) = 1/p.val ∧
      (1-theta)*(p.val-r)/r = p.val/(n:ℝ) := by
  dsimp only
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hp0 : 0 < p.val := p.pos
  have hr0 : 0 < r := by linarith only [hr1]
  have hpr : 0 < p.val-r := by linarith only [hrP]
  have hnr : 0 < (n:ℝ)-r := by linarith only [hrN]
  have hden : 0 < p.val+(n:ℝ) := by positivity
  have hrt : r*(p.val+(n:ℝ)) < p.val*(n:ℝ) := (lt_div_iff₀ hden).1 hrT
  have hthetaNum : 0 < p.val*((n:ℝ)-r)-(n:ℝ)*r := by nlinarith only [hrt]
  have hthetaDen : 0 < (n:ℝ)*(p.val-r) := mul_pos hnR hpr
  have htheta0 : 0 < (p.val*((n:ℝ)-r)-(n:ℝ)*r)/((n:ℝ)*(p.val-r)) :=
    div_pos hthetaNum hthetaDen
  have hthetaNumLt : p.val*((n:ℝ)-r)-(n:ℝ)*r < (n:ℝ)*(p.val-r) := by
    have hpr0 : 0 < p.val*r := mul_pos hp0 hr0
    nlinarith only [hpr0]
  have htheta1 : (p.val*((n:ℝ)-r)-(n:ℝ)*r)/((n:ℝ)*(p.val-r)) < 1 :=
    (div_lt_one hthetaDen).2 hthetaNumLt
  have hq0 : 0 < r*(n:ℝ)/((n:ℝ)-r) := div_pos (mul_pos hr0 hnR) hnr
  have hqP : r*(n:ℝ)/((n:ℝ)-r) < p.val := by
    apply (div_lt_iff₀ hnr).2
    nlinarith only [hrt]
  have hmP : p.val < p.val+p.val*d/(n:ℝ) := by
    have hpd : 0 < p.val*d/(n:ℝ) := div_pos (mul_pos hp0 hd) hnR
    linarith
  have hqP' : 1*(r*(n:ℝ)/((n:ℝ)-r)) < p.val := by simpa only [one_mul] using hqP
  have ha : 1 < (p.val+p.val*d/(n:ℝ))/(r*(n:ℝ)/((n:ℝ)-r)) :=
    (lt_div_iff₀ hq0).2 (lt_trans hqP' hmP)
  have h : 0 < ((p.val+p.val*d/(n:ℝ))/(r*(n:ℝ)/((n:ℝ)-r))-1)*r*p.val/(p.val-r) :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr ha) hr0) hp0) hpr
  have hnne : (n:ℝ) ≠ 0 := ne_of_gt hnR
  have hrne : r ≠ 0 := ne_of_gt hr0
  have hprne : p.val-r ≠ 0 := ne_of_gt hpr
  have hnrne : (n:ℝ)-r ≠ 0 := ne_of_gt hnr
  refine ⟨htheta0,htheta1,ha,h,?_,?_,?_⟩
  · field_simp [hnne,hrne,hprne,hnrne,p.pos.ne']
    ring
  · field_simp [hnne,hrne,hprne,hnrne,p.pos.ne']
    ring
  · field_simp [hnne,hrne,hprne,hnrne,p.pos.ne']
    ring

/- The power on a bounded nonnegative range has a globally Lipschitz
extension that vanishes at zero. -/
private theorem exists_cold_bounded_power_lipschitz_extension (a B : ℝ)
    (ha : 1 < a) (hB : 0 ≤ B) :
    ∃ F : ℝ → ℝ, LipschitzWith (Real.toNNReal (a*B^(a-1))) F ∧ F 0 = 0 ∧
      (∀ t, 0 ≤ t → t ≤ B → F t = t^a) ∧
      (∀ t, |t| ≤ B → F t = |t|^a) := by
  let hI : -B ≤ B := by linarith
  let P : ℝ → ℝ := fun t => ‖t‖^a
  let c : ℝ → ℝ := fun t => (Set.projIcc (-B) B hI t : ℝ)
  let F : ℝ → ℝ := P ∘ c
  have hP : ContDiff ℝ 1 P := by
    simpa only [P, id_eq] using (contDiff_id.norm_rpow ha)
  have hderiv (x : ℝ) : ‖deriv P x‖ ≤ a*|x|^(a-1) := by
    have hh := norm_fderiv_norm_rpow_le
      (differentiable_id : Differentiable ℝ (fun t : ℝ => t)) (x := x) ha
    simpa only [P, Real.norm_eq_abs, id_eq, fderiv_id, norm_deriv_eq_norm_fderiv,
      ContinuousLinearMap.norm_id, mul_one] using hh
  have hPbound (x : ℝ) (hx : x ∈ Set.Icc (-B) B) :
      ‖deriv P x‖₊ ≤ Real.toNNReal (a*B^(a-1)) := by
    have hxabs : |x| ≤ B := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hexp : 0 ≤ a-1 := by linarith
    have hpow : |x|^(a-1) ≤ B^(a-1) := Real.rpow_le_rpow (abs_nonneg x) hxabs hexp
    have hreal : ‖deriv P x‖ ≤ a*B^(a-1) := by
      calc
        ‖deriv P x‖ ≤ a*|x|^(a-1) := hderiv x
        _ ≤ a*B^(a-1) := mul_le_mul_of_nonneg_left hpow (by linarith [ha])
    have hnonneg : 0 ≤ a*B^(a-1) := mul_nonneg (by linarith [ha])
      (Real.rpow_nonneg hB (a-1))
    have hnn : (‖deriv P x‖).toNNReal = ‖deriv P x‖₊ := by
      rw [Real.toNNReal_eq_nnnorm_of_nonneg (norm_nonneg (deriv P x))]
      simp
    rw [← hnn]
    exact Real.toNNReal_le_toNNReal hreal
  have hP_lip : LipschitzOnWith (Real.toNNReal (a*B^(a-1))) P (Set.Icc (-B) B) :=
    Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ => (hP.differentiable (by norm_num) x)) hPbound (convex_Icc _ _)
  have hc_lip : LipschitzWith 1 c := LipschitzWith.projIcc hI
  have hc_range (x : ℝ) : c x ∈ Set.Icc (-B) B := (Set.projIcc (-B) B hI x).property
  have hclip (x : ℝ) (hx : x ∈ Set.Icc (-B) B) : c x = x := by
    simpa only [c] using congrArg Subtype.val (Set.projIcc_of_mem hI hx)
  have hF_lip : LipschitzWith (Real.toNNReal (a*B^(a-1))) F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (P (c x)) (P (c y)) ≤ _
    calc
      dist (P (c x)) (P (c y)) ≤ (Real.toNNReal (a*B^(a-1) : ℝ) : ℝ) * dist (c x) (c y) :=
        hP_lip.dist_le_mul (c x) (hc_range x) (c y) (hc_range y)
      _ ≤ (Real.toNNReal (a*B^(a-1) : ℝ) : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_left (by simpa using hc_lip.dist_le_mul x y)
          (NNReal.coe_nonneg (Real.toNNReal (a*B^(a-1))) )
  refine ⟨F, hF_lip, ?_, ?_, ?_⟩
  · have hz : (0 : ℝ) ∈ Set.Icc (-B) B := by constructor <;> linarith
    change P (c 0) = 0
    rw [hclip 0 hz]
    simp [P, Real.norm_eq_abs, Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one ha))]
  · intro t ht0 htB
    have htI : t ∈ Set.Icc (-B) B := ⟨by linarith [hB,ht0], htB⟩
    simp [F, P, hclip t htI, abs_of_nonneg ht0]
  · intro t ht
    have htI : t ∈ Set.Icc (-B) B := abs_le.mp ht
    simp [F, P, hclip t htI]

private theorem cold_deriv_power_of_eq_on_range (F : ℝ → ℝ) (a B t : ℝ)
    (ha : 1 < a) (hF : ∀ x, |x| ≤ B → F x = |x|^a)
    (ht0 : 0 ≤ t) (htB : t < B) :
    deriv F t = a*t^(a-1) := by
  have hB0 : 0 < B := lt_of_le_of_lt ht0 htB
  have htI : t ∈ Set.Ioo (-B) B := ⟨by linarith [hB0,ht0],htB⟩
  have hlocal : F =ᶠ[𝓝 t] (fun x : ℝ => ‖x‖^a) := by
    filter_upwards [isOpen_Ioo.mem_nhds htI] with x hx
    rw [hF x (abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩)]
    simp only [Real.norm_eq_abs]
  rw [hlocal.deriv_eq]
  have hd := (hasDerivAt_norm_rpow t ha).deriv
  rw [hd]
  simp only [Real.norm_eq_abs, abs_of_nonneg ht0]
  by_cases htpos : t = 0
  · subst t
    have hpowzero : (0 : ℝ)^(a-1) = 0 :=
      Real.zero_rpow (ne_of_gt (by linarith [ha] : 0 < a-1))
    simp [hpowzero]
  · have htpos' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htpos)
    have hp : t^(a-2)*t = t^(a-1) := by
      calc
        t^(a-2)*t = t^(a-2)*t^(1:ℝ) := by rw [Real.rpow_one]
        _ = t^((a-2)+(1:ℝ)) := by rw [← Real.rpow_add htpos']
        _ = t^(a-1) := by congr 1; ring
    calc
      a*t^(a-2)*t = a*(t^(a-2)*t) := by ring
      _ = a*t^(a-1) := by rw [hp]

private theorem cold_w10p_nonnegative_power_composition {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (p r : PParabolic.Exponent) (hrp : r.val ≤ p.val) (u : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (a B0 B : ℝ) (ha : 1 < a) (hB0 : 0 ≤ B0) (hB0B : B0 < B)
    (hbound : ∀ᵐ x ∂volume.restrict D,
      0 ≤ u.toW1pFunction.toFun x ∧ u.toW1pFunction.toFun x ≤ B0) :
    ∃ w : PParabolic.FunctionSpaces.W10pFunction D r.q,
      w.toW1pFunction.toFun =ᵐ[volume.restrict D]
        (fun x => (u.toW1pFunction.toFun x)^a) ∧
      w.toW1pFunction.grad =ᵐ[volume.restrict D]
        (fun x i => a*(u.toW1pFunction.toFun x)^(a-1)*u.toW1pFunction.grad x i) := by
  have hB : 0 ≤ B := le_trans hB0 hB0B.le
  obtain ⟨F,hF,hF0,hFpow,hFsym⟩ :=
    exists_cold_bounded_power_lipschitz_extension a B ha hB
  have hboundB : ∀ᵐ x ∂volume.restrict D,
      0 ≤ u.toW1pFunction.toFun x ∧ u.toW1pFunction.toFun x ≤ B :=
    hbound.mono fun x hx => ⟨hx.1,le_trans hx.2 hB0B.le⟩
  obtain ⟨w,hwval,hwgrad⟩ := cold_w10p_bounded_power_composition
    hD hDbounded p r hrp u F (Real.toNNReal (a*B^(a-1))) hF hF0 a B hFpow hboundB
  refine ⟨w,hwval,?_⟩
  rw [hwgrad]
  filter_upwards [hbound] with x hx
  have htx : u.toW1pFunction.toFun x < B := lt_of_le_of_lt hx.2 hB0B
  have hderiv := cold_deriv_power_of_eq_on_range F a B
    (u.toW1pFunction.toFun x) ha hFsym hx.1 htx
  funext i
  rw [hderiv]

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate

private theorem cold_gn_holder_triple {r p s : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hs : 0 < s) (h : 1 / s + 1 / p = 1 / r) :
    (ENNReal.ofReal s).HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal r) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_inv_of_pos hp,
    ← ENNReal.ofReal_inv_of_pos hr]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simpa [one_div] using h

private theorem cold_gn_interpolate_enorm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → ℝ≥0∞) (hF : AEMeasurable F μ) (Q d theta h : ℝ)
    (hd : 0 ≤ d) (hQ : 0 ≤ Q) (hθ0 : 0 ≤ theta) (hθ1 : theta ≤ 1)
    (hidentity : h = theta * Q + (1 - theta) * d) :
    ∫⁻ x, F x ^ h ∂μ ≤
      (∫⁻ x, F x ^ Q ∂μ) ^ theta * (∫⁻ x, F x ^ d ∂μ) ^ (1 - theta) := by
  have hsplit (x : α) : F x ^ h = (F x ^ Q) ^ theta * (F x ^ d) ^ (1 - theta) := by
    rw [hidentity, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    rw [ENNReal.rpow_add_of_nonneg (theta * Q) ((1 - theta) * d)
      (mul_nonneg hθ0 hQ) (mul_nonneg (sub_nonneg.mpr hθ1) hd)]
    congr 1 <;> ring
  calc
    ∫⁻ x, F x ^ h ∂μ =
        ∫⁻ x, (F x ^ Q) ^ theta * (F x ^ d) ^ (1 - theta) ∂μ := by
      apply lintegral_congr
      exact hsplit
    _ ≤ (∫⁻ x, F x ^ Q ∂μ) ^ theta * (∫⁻ x, F x ^ d ∂μ) ^ (1 - theta) :=
      ENNReal.lintegral_mul_norm_pow_le (hF.pow_const Q) (hF.pow_const d)
        hθ0 (sub_nonneg.mpr hθ1) (by ring)

private theorem cold_enorm_rpow_rpow (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    ‖x ^ a‖ₑ ^ b = ENNReal.ofReal x ^ (a * b) := by
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hx a),
    ← ENNReal.ofReal_rpow_of_nonneg hx ha, ← ENNReal.rpow_mul]

private theorem cold_gn_absorb_enorm {X M E K : ℝ≥0∞} (n : ℕ) (P q theta s : ℝ)
    (hP : 0 < P) (htheta : 0 ≤ theta) (hs : 0 < s)
    (hidentity : 1 / q = theta / s + 1 / P)
    (hmoment : ((1 - theta) / s) * P = P / (n : ℝ))
    (hX : X < ⊤) (hXne : X ≠ 0)
    (hbound : X ^ (1 / q) ≤ K * X ^ (theta / s) * M ^ ((1 - theta) / s) * E ^ (1 / P)) :
    X ≤ K ^ P * E * M ^ (P / (n : ℝ)) := by
  have hthetaS : 0 ≤ theta / s := div_nonneg htheta hs.le
  have hPpos : 0 < 1 / P := one_div_pos.mpr hP
  have hfactor : X ^ (theta / s) ≠ 0 := by
    intro hz
    rcases ENNReal.rpow_eq_zero_iff.mp hz with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact hXne hx
    · exact (ne_of_lt hX) hx
  have hfactorTop : X ^ (theta / s) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hthetaS hX.ne).ne
  have hsplit : X ^ (1 / q) = X ^ (theta / s) * X ^ (1 / P) := by
    rw [hidentity, ENNReal.rpow_add_of_nonneg (theta / s) (1 / P) hthetaS hPpos.le]
  have hcancel : X ^ (1 / P) ≤ K * M ^ ((1 - theta) / s) * E ^ (1 / P) := by
    apply (ENNReal.mul_le_mul_iff_left hfactor hfactorTop).mp
    calc
      X ^ (1 / P) * X ^ (theta / s) = X ^ (theta / s) * X ^ (1 / P) := mul_comm _ _
      _ = X ^ (1 / q) := hsplit.symm
      _ ≤ K * X ^ (theta / s) * M ^ ((1 - theta) / s) * E ^ (1 / P) := hbound
      _ = (K * M ^ ((1 - theta) / s) * E ^ (1 / P)) * X ^ (theta / s) := by ac_rfl
  have hpow := ENNReal.rpow_le_rpow hcancel hP.le
  have hleft : (X ^ (1 / P)) ^ P = X := by
    rw [← ENNReal.rpow_mul]
    rw [one_div_mul_cancel hP.ne', ENNReal.rpow_one]
  rw [hleft, ENNReal.mul_rpow_of_nonneg _ _ hP.le,
    ENNReal.mul_rpow_of_nonneg _ _ hP.le] at hpow
  simp only [← ENNReal.rpow_mul] at hpow
  rw [one_div_mul_cancel hP.ne', hmoment] at hpow
  rw [ENNReal.rpow_one] at hpow
  calc
    X ≤ K ^ P * M ^ (P / (n : ℝ)) * E := hpow
    _ = K ^ P * E * M ^ (P / (n : ℝ)) := by ac_rfl

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_spatial_gn_zeroTrace {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (r : ℝ) (hr1 : 1 < r) (hrP : r < p.val) (hrN : r < (n : ℝ))
    (hrT : r < p.val*(n:ℝ)/(p.val+(n:ℝ)))
    (d : ℝ) (hd : 0 < d) (hd2 : d ≤ 2)
    (u : PParabolic.FunctionSpaces.W10pFunction D p.q) (B0 : ℝ) (hB0 : 0 ≤ B0)
    (hbound : ∀ᵐ x ∂volume.restrict D,
      0 ≤ u.toW1pFunction.toFun x ∧ u.toW1pFunction.toFun x ≤ B0) :
    let qSob := r*(n:ℝ)/((n:ℝ)-r)
    let aMax := (p.val+2*p.val/(n:ℝ))/qSob
    let C := ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
        (n:ℝ≥0∞)*ENNReal.ofReal aMax+1) ^ p.val
    ∫⁻ x, ‖u.toW1pFunction.toFun x‖ₑ ^ (p.val+p.val*d/(n:ℝ)) ∂volume.restrict D ≤
      C * (∫⁻ x, ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ₑ ^ p.val
        ∂volume.restrict D) *
        (∫⁻ x, ‖u.toW1pFunction.toFun x‖ₑ ^ d ∂volume.restrict D) ^ (p.val/(n:ℝ)) := by
  dsimp only
  let μ := volume.restrict D
  let P := p.val
  let Q := p.val+p.val*d/(n:ℝ)
  let q := r*(n:ℝ)/((n:ℝ)-r)
  let a := Q/q
  let theta := (p.val*((n:ℝ)-r)-(n:ℝ)*r)/((n:ℝ)*(p.val-r))
  let h := (a-1)*r*p.val/(p.val-r)
  let s := r*p.val/(p.val-r)
  let F : PParabolic.Space n → ℝ≥0∞ := fun x => ‖u.toW1pFunction.toFun x‖ₑ
  let X : ℝ≥0∞ := ∫⁻ x, F x ^ Q ∂μ
  let M : ℝ≥0∞ := ∫⁻ x, F x ^ d ∂μ
  let Y : ℝ≥0∞ := ∫⁻ x, F x ^ h ∂μ
  let E : ℝ≥0∞ := ∫⁻ x,
    ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ₑ ^ P ∂μ
  let rExp : PParabolic.Exponent := ⟨r, by linarith only [hr1]⟩
  let R : ℝ≥0 := ⟨r, by linarith only [hr1]⟩
  let Qs : ℝ≥0 := ⟨q, by
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact (div_pos (mul_pos (by linarith only [hr1]) hnR)
      (by linarith only [hrN])).le⟩
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hids := Wiener.LocalEnergy.Degenerate.cold_gn_subcritical_identities n hn p hp r hr1 hrP hrN hrT d hd
  rcases hids with ⟨hθ0,hθ1,ha,hh0,hhinterp,hrecip,hmoment⟩
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hqpos : 0 < q := by
    dsimp [q]
    exact div_pos (mul_pos (by linarith only [hr1]) hnR) (by linarith only [hrN])
  have hapos : 1 < a := by simpa [a,Q,q] using ha
  have hhpos : 0 < h := by simpa [h] using hh0
  have hspos : 0 < s := by
    dsimp [s]
    exact div_pos (mul_pos (by linarith only [hr1]) p.pos) (by linarith only [hrP])
  have hsInv : 1/s = (p.val-r)/(r*p.val) := by
    dsimp [s]
    have hr0 : r ≠ 0 := ne_of_gt (by linarith only [hr1])
    have hpr0 : p.val-r ≠ 0 := ne_of_gt (by linarith only [hrP])
    field_simp [hr0,p.pos.ne',hpr0]
  have hr0 : r ≠ 0 := ne_of_gt (by linarith only [hr1])
  have hpr0 : p.val-r ≠ 0 := ne_of_gt (by linarith only [hrP])
  have hsInvInv : s⁻¹=(p.val-r)/(r*p.val) := by simpa only [one_div] using hsInv
  have hthetaDiv : theta/s=theta*(p.val-r)/(r*p.val) := by
    calc
      theta/s = theta*s⁻¹ := by ring
      _ = theta*((p.val-r)/(r*p.val)) := by rw [hsInvInv]
      _ = theta*(p.val-r)/(r*p.val) := by ring
  have hIdentity : 1/q=theta/s+1/P := by
    have hh' : 1/q-theta*(p.val-r)/(r*p.val)=1/P := by
      simpa [q,theta,P] using hrecip
    calc
      1/q = theta*(p.val-r)/(r*p.val)+1/P := by linarith only [hh']
      _ = theta/s+1/P := by rw [← hthetaDiv]
  have hMoment : ((1-theta)/s)*P=P/(n:ℝ) := by
    calc
      ((1-theta)/s)*P = (1-theta)*(1/s)*P := by ring
      _ = (1-theta)*((p.val-r)/(r*p.val))*P := by rw [← hsInv]
      _ = (1-theta)*(p.val-r)/r := by field_simp [hr0,p.pos.ne']; ring
      _ = P/(n:ℝ) := by simpa [theta,P] using hmoment
  have hqInv : q⁻¹=r⁻¹-(n:ℝ)⁻¹ := by
    dsimp [q]
    have hnDiff : (n:ℝ)-r ≠ 0 := ne_of_gt (sub_pos.mpr hrN)
    field_simp [hr0,hnR.ne',hnDiff]
  have hRval : (R:ℝ)=r := NNReal.coe_mk r (by linarith only [hr1])
  have hQsval : (Qs:ℝ)=q := NNReal.coe_mk q hqpos.le
  have hqNN : (Qs:ℝ)⁻¹=(R:ℝ)⁻¹-(n:ℝ)⁻¹ := by
    rw [hQsval,hRval]
    exact hqInv
  have hzero : 1/r-1/rExp.val=0 := by
    change 1/r-1/r=0
    ring
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  have hfmeas : AEStronglyMeasurable (u.toW1pFunction.toFun) μ :=
    u.toW1pFunction.memLp.aestronglyMeasurable
  have hfBound : ∀ᵐ x ∂μ, ‖u.toW1pFunction.toFun x‖ ≤ B0 := by
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hXtop : X < ⊤ := by
    have hmem : MemLp u.toW1pFunction.toFun (ENNReal.ofReal Q) μ :=
      MemLp.of_bound hfmeas B0 hfBound
    simpa [X,F,μ,Q,ENNReal.toReal_ofReal hQpos.le] using
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (ne_of_gt (ENNReal.ofReal_pos.mpr hQpos)) ENNReal.ofReal_ne_top hmem.eLpNorm_lt_top)
  have hcomp := Wiener.LocalEnergy.Degenerate.cold_w10p_nonnegative_power_composition hD hDbounded p rExp
    (le_of_lt hrP) u (a := a) (B0 := B0) (B := B0+1) hapos hB0
    (by linarith) (by
      filter_upwards [hbound] with x hx
      exact ⟨hx.1, le_trans hx.2 (by linarith)⟩)
  obtain ⟨w,hwval,hwgrad⟩ := hcomp
  have hpowmem : ∫⁻ x, ‖w.toW1pFunction.toFun x‖ₑ ^ q ∂μ = X := by
    apply lintegral_congr_ae
    filter_upwards [hwval,hbound] with x hxv hx
    rw [hxv,Wiener.LocalEnergy.Degenerate.cold_enorm_rpow_rpow (u.toW1pFunction.toFun x) a q hx.1 (by linarith)]
    have hqa : a*q=Q := by dsimp [a]; field_simp [ne_of_gt hqpos]
    rw [hqa]
    simp [F,Real.enorm_eq_ofReal_abs,abs_of_nonneg hx.1]
  have hSob := (PParabolic.FunctionSpaces.W10pFunction.Internal.quantitative_sobolev (u := w) hDbounded rExp R Qs
    (by exact_mod_cast hr1.le) le_rfl (by exact_mod_cast hrN) (by
      exact hqNN))
  have hSob' : eLpNorm w.toW1pFunction.toFun Qs μ ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
        ∑ i : Fin n, eLpNorm (fun x => w.toW1pFunction.grad x i) rExp.q μ := by
    rw [hRval, hzero, ENNReal.rpow_zero, one_mul] at hSob
    simpa [μ] using hSob
  have hYbound : Y ≤ X ^ theta * M ^ (1-theta) :=
    Wiener.LocalEnergy.Degenerate.cold_gn_interpolate_enorm μ F
      hfmeas.enorm Q d theta h
      (by linarith only [hd]) (by linarith only [hQpos]) hθ0.le hθ1.le hhinterp
  have hFmeas : AEStronglyMeasurable
      (fun x : PParabolic.Space n => ‖u.toW1pFunction.toFun x‖ ^ (a-1)) μ := by
    have hpow : 0 ≤ a-1 := by linarith only [hapos]
    have hscalar : Continuous (fun t : ℝ => ‖t‖ ^ (a-1)) :=
      continuous_norm.rpow_const (fun _ => Or.inr hpow)
    have hAEM : AEMeasurable
        (fun x : PParabolic.Space n => ‖u.toW1pFunction.toFun x‖ ^ (a-1)) μ := by
      exact hscalar.measurable.comp_aemeasurable hfmeas.aemeasurable
    exact hAEM.aestronglyMeasurable
  let F0 : PParabolic.Space n → ℝ := fun x => a * (‖u.toW1pFunction.toFun x‖ ^ (a-1))
  have hF0meas : AEStronglyMeasurable F0 μ := by
    exact hFmeas.const_mul a
  have hF0norm : eLpNorm F0 (ENNReal.ofReal s) μ =
      ENNReal.ofReal a * Y ^ (1/s) := by
    rw [show F0 = a • (fun x : PParabolic.Space n => ‖u.toW1pFunction.toFun x‖ ^ (a-1)) by
      funext x; simp [F0, smul_eq_mul]]
    rw [eLpNorm_const_smul]
    have haabs : ‖a‖ₑ=ENNReal.ofReal a := by
      rw [Real.enorm_eq_ofReal_abs,abs_of_pos (by linarith only [hapos])]
    rw [haabs,eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hspos)) ENNReal.ofReal_ne_top hFmeas]
    have hlin : ∫⁻ x, ‖‖u.toW1pFunction.toFun x‖ ^ (a-1)‖ₑ ^ s ∂μ = Y := by
      apply lintegral_congr_ae
      filter_upwards with x
      have hBase := Wiener.LocalEnergy.Degenerate.cold_enorm_rpow_rpow (‖u.toW1pFunction.toFun x‖)
        (a-1) s (norm_nonneg _) (by linarith only [hapos])
      have hhs : (a-1)*s=h := by dsimp [h,s]; ring
      simpa [F,Y,Real.enorm_eq_ofReal_abs,Real.norm_eq_abs,hhs] using hBase
    rw [ENNReal.toReal_ofReal hspos.le,hlin]
  have hHolderReal : 1/s+1/p.val=1/r := by
    dsimp [s]
    field_simp [hr0,p.pos.ne',hpr0]
    ring
  have hHolder : (ENNReal.ofReal s).HolderTriple p.q rExp.q :=
    Wiener.LocalEnergy.Degenerate.cold_gn_holder_triple (by linarith only [hr1]) p.pos hspos hHolderReal
  have hgradNorm (i : Fin n) :
      eLpNorm (fun x => u.toW1pFunction.grad x i) p.q μ ≤ E ^ (1/P) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero ENNReal.ofReal_ne_top
      (u.toW1pFunction.gradMemLp i).aestronglyMeasurable, p.q_toReal]
    apply ENNReal.rpow_le_rpow _ (div_nonneg zero_le_one p.pos.le)
    apply lintegral_mono
    intro x
    have hcoord : ‖u.toW1pFunction.grad x i‖ ≤
        ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ := by
      simpa [PParabolic.HilbertVec.ofVec] using
        (PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) i)
    change ‖u.toW1pFunction.grad x i‖ₑ ^ p.val ≤
      ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ₑ ^ P
    have hcoordEnorm : ‖u.toW1pFunction.grad x i‖ₑ ≤
        ‖PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)‖ₑ := by
      simpa [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs] using
        (ENNReal.ofReal_le_ofReal hcoord)
    exact ENNReal.rpow_le_rpow hcoordEnorm p.pos.le
  have hgradProduct (i : Fin n) :
      eLpNorm (fun x => F0 x * u.toW1pFunction.grad x i) rExp.q μ ≤
        eLpNorm F0 (ENNReal.ofReal s) μ * eLpNorm
          (fun x => u.toW1pFunction.grad x i) p.q μ := by
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm
      (p := ENNReal.ofReal s) (q := p.q) (r := rExp.q)
      (f := F0) (g := fun x => u.toW1pFunction.grad x i)
      (fun x y : ℝ => x*y) 1 continuous_mul
      hF0meas (u.toW1pFunction.gradMemLp i).aestronglyMeasurable
      (Eventually.of_forall fun _ => by simp) (hpqr := hHolder)
    simpa using h
  have hderiv (i : Fin n) :
      eLpNorm (fun x => w.toW1pFunction.grad x i) rExp.q μ ≤
        ENNReal.ofReal a * Y ^ (1/s) * E ^ (1/P) := by
    have heq : (fun x => w.toW1pFunction.grad x i) =ᵐ[μ]
        (fun x => F0 x * u.toW1pFunction.grad x i) := by
      filter_upwards [hwgrad,hbound] with x hg hx
      have hxnorm : ‖u.toW1pFunction.toFun x‖=u.toW1pFunction.toFun x := by
        rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
      have hgi := congrFun hg i
      dsimp [F0]
      rw [hgi]
      simp [abs_of_nonneg hx.1]
    rw [eLpNorm_congr_ae heq]
    calc
      eLpNorm (fun x => F0 x * u.toW1pFunction.grad x i) rExp.q μ ≤
          eLpNorm F0 (ENNReal.ofReal s) μ *
            eLpNorm (fun x => u.toW1pFunction.grad x i) p.q μ := hgradProduct i
      _ ≤ (ENNReal.ofReal a * Y^(1/s)) * E^(1/P) := by
        rw [hF0norm]
        exact mul_le_mul' le_rfl (hgradNorm i)
  have hsum : (∑ i : Fin n, eLpNorm (fun x => w.toW1pFunction.grad x i) rExp.q μ) ≤
      (n:ℝ≥0∞) * (ENNReal.ofReal a * Y^(1/s) * E^(1/P)) := by
    calc
      _ ≤ ∑ _i : Fin n, (ENNReal.ofReal a * Y^(1/s) * E^(1/P)) :=
        Finset.sum_le_sum fun i _ => hderiv i
      _ = (n:ℝ≥0∞) * (ENNReal.ofReal a * Y^(1/s) * E^(1/P)) := by simp
  let K := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
    (n:ℝ≥0∞) * ENNReal.ofReal a + 1
  have hnormBound : eLpNorm w.toW1pFunction.toFun Qs μ ≤
      K * Y^(1/s) * E^(1/P) := by
    calc
      _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
          ∑ i : Fin n, eLpNorm (fun x => w.toW1pFunction.grad x i) rExp.q μ := hSob'
      _ ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
          ((n:ℝ≥0∞) * (ENNReal.ofReal a * Y^(1/s) * E^(1/P))) :=
        by gcongr
      _ ≤ K * Y^(1/s) * E^(1/P) := by
        dsimp [K]
        simp only [add_mul, one_mul, mul_assoc]
        exact le_add_of_nonneg_right (by positivity)
  have hnormX : eLpNorm w.toW1pFunction.toFun Qs μ = X^(1/q) := by
    have hQsEq : (Qs : ℝ≥0∞) = ENNReal.ofReal q := by
      calc
        (Qs : ℝ≥0∞) = ↑(NNReal.mk q hqpos.le) := rfl
        _ = ENNReal.ofReal q := (ENNReal.ofReal_eq_coe_nnreal hqpos.le).symm
    rw [hQsEq, eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hqpos)) ENNReal.ofReal_ne_top
      w.toW1pFunction.memLp.aestronglyMeasurable]
    rw [ENNReal.toReal_ofReal hqpos.le, hpowmem]
  have hYroot : Y^(1/s) ≤ X^(theta/s)*M^((1-theta)/s) := by
    have h := ENNReal.rpow_le_rpow hYbound (div_nonneg zero_le_one hspos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hspos.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h
    convert h using 1
    congr 1
    field_simp [ne_of_gt hspos]
    ring_nf
  have hKle : K ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
        (n:ℝ≥0∞) * ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/q) + 1 := by
    dsimp [K]
    gcongr
    exact (show a ≤ (p.val+2*p.val/(n:ℝ))/q from by
      dsimp [a,Q,q,P]
      apply div_le_div_of_nonneg_right ?_ hqpos.le
      calc
        p.val + p.val*d/(n:ℝ) ≤ p.val + (p.val*2)/(n:ℝ) :=
          add_le_add le_rfl (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd2 p.pos.le) hnR.le)
        _ = p.val + 2*p.val/(n:ℝ) := by ring_nf)
  have hmain : X^(1/q) ≤ K * X^(theta/s) * M^((1-theta)/s) * E^(1/P) := by
    rw [← hnormX]
    calc
      _ ≤ K * Y^(1/s) * E^(1/P) := hnormBound
      _ ≤ K * (X^(theta/s)*M^((1-theta)/s)) * E^(1/P) := by
        gcongr
      _ = K * X^(theta/s) * M^((1-theta)/s) * E^(1/P) := by ac_rfl
  have hgn : X ≤ K^p.val * E * M^(p.val/(n:ℝ)) := by
    by_cases hX0 : X=0
    · simp [hX0]
    · exact Wiener.LocalEnergy.Degenerate.cold_gn_absorb_enorm n P q theta s p.pos hθ0.le hspos
        hIdentity hMoment hXtop hX0 hmain
  let aMax := (p.val+2*p.val/(n:ℝ))/q
  let Cbar := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
      (n:ℝ≥0∞) * ENNReal.ofReal aMax + 1
  have hC : K^p.val ≤ Cbar^p.val :=
    ENNReal.rpow_le_rpow (show K ≤ Cbar from by
      change K ≤ (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
        (n:ℝ≥0∞) * ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/q) + 1
      exact hKle) p.pos.le
  have hfinal : X ≤ Cbar^p.val * E * M^(p.val/(n:ℝ)) := by
    calc
      X ≤ K^p.val * E * M^(p.val/(n:ℝ)) := hgn
      _ ≤ Cbar^p.val * E * M^(p.val/(n:ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)
  exact (by
    simpa [Cbar, aMax, q, P, X, M, E, μ] using hfinal)

end Wiener.LocalEnergy.Degenerate
