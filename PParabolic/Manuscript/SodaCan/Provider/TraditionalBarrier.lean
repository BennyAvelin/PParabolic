/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.API.IsTraditionalBarrier
public import PParabolic.Examples.SodaCan.TraditionalBarrier
public import PParabolic.Equation.Analysis.SpaceTimeDilation
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Provider for the frozen statement from arXiv:2610.06497v1,
thm:traditional-barrier, main.tex:273-276. -/

public section

open Set Filter
open scoped Topology
open PParabolic.Examples.SodaCan.Traditional

namespace PParabolic.Internal.SodaCan

private theorem cuspDomain_eq_timeDilation_preimage {n : ℕ} {l θ : ℝ}
    (hθ : 0 < θ) :
    PParabolic.Examples.cuspDomain (n := n) l θ =
      PParabolic.Equation.Analysis.bb26TimeDilation θ⁻¹ ⁻¹'
        PParabolic.Examples.cuspDomain (n := n) l 1 := by
  ext z
  rcases z with ⟨x, t⟩
  simp [Set.mem_preimage, PParabolic.Equation.Analysis.bb26TimeDilation,
    PParabolic.Examples.cuspDomain]
  have htime : -(θ⁻¹ * t) = θ⁻¹ * (-t) := by ring
  have hb : 0 < θ⁻¹ := inv_pos.mpr hθ
  constructor
  · rintro ⟨ht0, htcusp, hside⟩
    refine ⟨?_, ?_, ?_⟩
    · have hneg : 0 < -t := by linarith
      have hpos : 0 < θ⁻¹ * (-t) := mul_pos hb hneg
      rw [← htime] at hpos
      linarith
    · have hmul := mul_lt_mul_of_pos_left htcusp hb
      calc
        -(θ⁻¹ * t) = θ⁻¹ * (-t) := htime
        _ < PParabolic.spatialLength x ^ l := by
          calc
            θ⁻¹ * (-t) < θ⁻¹ * (θ * PParabolic.spatialLength x ^ l) := hmul
            _ = PParabolic.spatialLength x ^ l := by
              field_simp [hθ.ne']

    · have hmul : θ * PParabolic.spatialLength x ^ l < θ * 1 := by
        simpa using hside
      exact lt_of_mul_lt_mul_left hmul hθ.le
  · rintro ⟨ht0, htcusp, hside⟩
    have hpos : 0 < θ⁻¹ * (-t) := by
      calc
        0 < -(θ⁻¹ * t) := by linarith
        _ = θ⁻¹ * (-t) := htime
    have htcusp' : θ⁻¹ * (-t) < PParabolic.spatialLength x ^ l := by
      calc
        θ⁻¹ * (-t) = -(θ⁻¹ * t) := htime.symm
        _ < PParabolic.spatialLength x ^ l := htcusp
    refine ⟨?_, ?_, ?_⟩
    · have hneg : 0 < -t := (mul_pos_iff_of_pos_left hb).mp hpos
      linarith
    · calc
        -t = θ * (θ⁻¹ * (-t)) := by
          field_simp [hθ.ne']
        _ < θ * PParabolic.spatialLength x ^ l :=
          mul_lt_mul_of_pos_left htcusp' hθ
    · simpa [mul_one] using mul_lt_mul_of_pos_left hside hθ

/-- The BB26 amplitude at inverse height is exactly the source factor
θ^(-1/(p-2)). -/
theorem traditionalBarrier_height_amplitude {p : PParabolic.Exponent}
    (hp : p.val ≠ 2) {θ : ℝ} (hθ : 0 < θ) :
    PParabolic.Equation.Analysis.bb26TimeAmplitude p hp θ⁻¹ =
      θ ^ (-(1 / (p.val - 2))) := by
  dsimp [PParabolic.Equation.Analysis.bb26TimeAmplitude]
  exact (Real.rpow_neg_eq_inv_rpow θ (1 / (p.val - 2))).symm

/-- The height-θ theorem is the exact BB26 time and amplitude transport of
the source's unit-height profile. -/
theorem exists_traditionalBarrier {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (l θ : ℝ) (hl : 0 < l) (hθ : 0 < θ) :
    let Θ := PParabolic.Examples.cuspDomain (n := n) l θ
    ∃ h0 : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ,
      ∃ w : PParabolic.Space n × ℝ → EReal,
        PParabolic.IsTraditionalBarrier p Θ ⟨0, h0⟩ w := by
  let D := PParabolic.Examples.cuspDomain (n := n) l 1
  let b := θ⁻¹
  let U := PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' D
  have hb : 0 < b := inv_pos.mpr hθ
  have hdomain : PParabolic.Examples.cuspDomain (n := n) l θ = U := by
    simpa [D, U, b] using cuspDomain_eq_timeDilation_preimage (n := n) (l := l) hθ
  have hdomain' : PParabolic.Examples.cuspDomain (n := n) l θ =
      PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' D := by
    simpa [U] using hdomain
  obtain ⟨h0, hunit⟩ :=
    PParabolic.Examples.SodaCan.Traditional.unit_barrier hn p hp l hl
  have h0θ :
      (0 : PParabolic.Space n × ℝ) ∈
        frontier (PParabolic.Examples.cuspDomain (n := n) l θ) :=
    PParabolic.Examples.sodaCan_origin_mem_frontier_all_parameters
      hn l θ hl hθ
  have h0U : (0 : PParabolic.Space n × ℝ) ∈ frontier U := by
    simpa [hdomain] using h0θ
  let ξU : frontier U := ⟨0, h0U⟩
  have hfrontMap :
      PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph b hb D ξU =
        ⟨0, h0⟩ := by
    apply Subtype.ext
    simp [ξU, PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph,
      PParabolic.Equation.Analysis.frontierHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilationHomeomorph,
      PParabolic.Equation.Analysis.bb26TimeDilation]
  have hunitAtMap :
      PParabolic.IsTraditionalBarrier p D
        (PParabolic.Equation.Analysis.bb26TimeDilationFrontierHomeomorph b hb D ξU)
        (fun z => (profile (n := n)
          (amplitude n p.val l (alpha p.val l)) (alpha p.val l) l z : EReal)) := by
    simpa only [hfrontMap] using hunit
  let hpne : p.val ≠ 2 := by linarith
  let u := fun z => (profile (n := n)
    (amplitude n p.val l (alpha p.val l)) (alpha p.val l) l z : EReal)
  let wTransport :=
    PParabolic.Equation.Analysis.bb26TimeDilationFunctionTransport
      p hpne b hb u
  have htransport :=
    PParabolic.Equation.Analysis.traditionalBarrier_spaceTimeDilation_bb26
      p hpne hb D ξU hunitAtMap
  let w := fun z =>
    ((θ ^ (-(1 / (p.val - 2))) : ℝ) : EReal) *
      (profile (n := n) (amplitude n p.val l (alpha p.val l))
        (alpha p.val l) l
        (PParabolic.Equation.Analysis.bb26TimeDilation b z) : EReal)
  have hwTransport : w = wTransport := by
    funext z
    dsimp [w, wTransport,
      PParabolic.Equation.Analysis.bb26TimeDilationFunctionTransport,
      PParabolic.Equation.Analysis.bb26TimeDilation]
    rw [traditionalBarrier_height_amplitude hpne hθ]
  have htransportSource :
      PParabolic.IsTraditionalBarrier p
        (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' D) ξU w := by
    rw [hwTransport]
    exact htransport
  refine ⟨h0θ, ⟨w, ?_⟩⟩
  change PParabolic.IsTraditionalBarrier p
    (PParabolic.Examples.cuspDomain (n := n) l θ) ⟨0, h0θ⟩ w
  rcases htransportSource with ⟨hsuper, hpositive, hzero, hother⟩
  have hsuper' :
      PParabolic.IsSuperparabolic p
        (PParabolic.Examples.cuspDomain (n := n) l θ) w := by
    simpa only [← hdomain'] using hsuper
  have hpositive' : ∀ z ∈ PParabolic.Examples.cuspDomain (n := n) l θ,
      0 < w z := by
    intro z hz
    have hzU : z ∈ PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' D := by
      simpa only [hdomain'] using hz
    exact hpositive z hzU
  have hzero' :
      Tendsto w
        (𝓝[PParabolic.Examples.cuspDomain (n := n) l θ]
          (0 : PParabolic.Space n × ℝ)) (𝓝 0) := by
    simpa only [ξU, ← hdomain'] using hzero
  have hother' : ∀ ξ ∈ frontier (PParabolic.Examples.cuspDomain (n := n) l θ),
      ξ ≠ (0 : PParabolic.Space n × ℝ) →
      0 < Filter.liminf w
        (𝓝[PParabolic.Examples.cuspDomain (n := n) l θ] ξ) := by
    intro ξ hξ hξne
    have hξU : ξ ∈ frontier
        (PParabolic.Equation.Analysis.bb26TimeDilation b ⁻¹' D) := by
      simpa only [hdomain'] using hξ
    have hξneU : ξ ≠ (ξU : PParabolic.Space n × ℝ) := by
      simpa [ξU] using hξne
    have hlim := hother ξ hξU hξneU
    simpa only [← hdomain'] using hlim
  exact ⟨hsuper', hpositive', hzero', hother'⟩

end PParabolic.Internal.SodaCan


open Lean Elab Command

elab "assert_sc1_traditional_provider_axioms" : command => do
  let declarations := (← getEnv).constants.toList.filterMap fun (name, _) =>
    let s := name.toString
    if s.startsWith "PParabolic.Internal.SodaCan." ||
        (s.startsWith "_private" && s.contains "SodaCan" && s.contains "TraditionalBarrier") then
      some name
    else none
  let names := declarations.map Name.toString
  let required := [
    "PParabolic.Internal.SodaCan.exists_traditionalBarrier",
    "PParabolic.Internal.SodaCan.traditionalBarrier_height_amplitude"]
  for name in required do
    unless names.contains name do
      throwError m!"SC1 provider axiom scan did not find {name}"
  let privateNames := names.filter (fun s =>
    s.startsWith "_private" && s.contains "SodaCan" && s.contains "TraditionalBarrier")
  unless !privateNames.isEmpty do
    throwError "SC1 provider axiom scan found no private helper declarations"
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    let axioms ← Lean.collectAxioms name
    let unexpected := axioms.toList.filter (fun ax => !permitted.contains ax)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on disallowed axioms: {unexpected}"
  logInfo m!"SC1 traditional provider axiom allowlist passed for {declarations.length} declarations including {privateNames.length} private helpers"

assert_sc1_traditional_provider_axioms
