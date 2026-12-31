module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Ext.Join.StructureLimit
import IntermittentField.Ext.Local.Poincare
import IntermittentField.Inviscid.Balance.LpLim.Cauchy
import IntermittentField.Inviscid.Bridge.Diffusivity
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Homogeneous
import QuenchedIntermittency.Zero.Limits.Lower
import ScalarMultifractal.Forced.Limit.FaceGrad
import ScalarMultifractal.Forced.Limit.Main
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Translate.LowerBound
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Shell.Actions

/-!
# The lower bound for the forced scalar at zero viscosity (proof of Lemma 13.5(b))

Source: `sections/14-forced.tex:160`. Lemma 13.5(a) holds on events `G_ν`, `ν > 0`. Along a sequence
`ν_j ↓ 0` on which the dissipation converges almost surely against one test function `χ ≤ 1_U`, the
event that `G_{ν_j}` holds for infinitely many `j` has the same bound, and on it (e.fo.low) passes
to the limit: `∫ χ dμ_θ > η` implies the lower bound for the mean gradients of `θ` with `𝒮⁰_p`. The
random measure `μ_θ` enters only through the limit in probability of the viscous dissipation, and
the scalar is formed with the reversed shells.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency QuenchedIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The moments of the mean gradients on the cells of a cube converge under locally uniform
convergence. -/
private theorem tendsto_cellAvg_cubeFaceGrad {v : ℕ → Vec d → ℝ} {θ : Vec d → ℝ}
    (hv : ∀ j, Continuous (v j))
    (hθ : Continuous θ) (h : TendstoLocallyUniformly v θ atTop) (x : Vec d) (n m : ℤ) {p : ℝ}
    (hp : 0 ≤ p) :
    Tendsto (fun j ↦ cellAvg (cellIndex d n m) fun z ↦
      vecNorm (cubeFaceGrad (x + latticePt n z) n (v j)) ^ p) atTop
      (𝓝 (cellAvg (cellIndex d n m) fun z ↦ vecNorm (cubeFaceGrad (x + latticePt n z) n θ) ^ p))
        := by
  have := (finite_cellIndex d n m).to_subtype
  have := Fintype.ofFinite (cellIndex d n m)
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  refine (tendsto_finsetSum _ fun z _ ↦ Tendsto.rpow_const ?_ (.inr hp)).div_const _
  exact (ShellQuadrupole.continuous_vecNorm.tendsto _).comp
    (tendsto_cubeFaceGrad (.of_forall hv) hθ h _ _)

/-- A test function `0 ≤ χ ≤ 1_U` sees at most the energy of `U`. -/
private theorem integral_test_le {U : Set (Vec d)} (hU : MeasurableSet U) {χ : Vec d → ℝ}
    (hχU : ∀ x, χ x ≤ U.indicator 1 x) (hχc : Continuous χ) (hχs : HasCompactSupport χ)
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) {ν : ℝ} (hν : 0 ≤ ν) :
    ∫ x, χ x * (ν * ‖u x‖ ^ 2) ≤ ∫ x in U, ν * ‖u x‖ ^ 2 := by
  have hi : Integrable fun x ↦ ν * ‖u x‖ ^ 2 := (Lp.memLp u).norm.integrable_sq.const_mul ν
  obtain ⟨B, hB⟩ := hχc.bounded_above_of_compact_support hχs
  rw [← integral_indicator hU]
  refine integral_mono (hi.bdd_mul hχc.aestronglyMeasurable (.of_forall hB))
    (hi.indicator hU) fun x ↦ ?_
  have h0 : 0 ≤ ν * ‖u x‖ ^ 2 := by positivity
  refine (mul_le_mul_of_nonneg_right (hχU x) h0).trans_eq ?_
  by_cases hx : x ∈ U <;> simp [hx]

/-- **Lemma 13.5(a) at zero viscosity.** `θ` is the continuous version of the inviscid resolvent of
`f` at the reversed shells, `g^ν` are the viscous resolvents, and `μ_θ` is a random measure such
that `∫ χ ν|∇θ^ν|² → ∫ χ dμ_θ` in probability for the test function `0 ≤ χ ≤ 1_U`, `U = x + □_{m'}`.
For `k₁ ≤ k ≤ m' - n - k_in` there is an event `G` with `P[Gᶜ] ≤ C₁ e^{-c₀ k}` on which
`∫ χ dμ_θ > η` implies the lower bound with `𝒮⁰_p(m' - k + 2 - n)`. -/
theorem forcedScalar_lowerBound (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ (cflat c₀ c₂ C₁ C₆ γ0 : ℝ), 0 < cflat ∧ 0 < c₀ ∧ 0 < c₂ ∧ 1 ≤ C₁ ∧ 1 ≤ C₆ ∧ 0 < γ0 ∧
      γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ (m' : ℤ) (η lam : ℝ), 0 < η → 0 < lam →
    ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) → ∀ hf : MemLp f 2 volume,
    ∃ k₁ : ℕ, ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    let kin : ℤ := max 2 ⌈C₆ * p / blockLength κ γ⌉ * blockLength κ γ + 2
    ∀ (θ : (ℤ → ShellField d) → Vec d → ℝ) (μθ : (ℤ → ShellField d) → Measure (Vec d))
      (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) →
        Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    (∀ᵐ ω ∂M.P.toMeasure, Continuous (θ ω) ∧ θ ω =ᵐ[volume] (inviscidResolvent hd hγ
      (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) →
    (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
    ∀ (x : Vec d) (χ : Vec d → ℝ), Continuous χ → HasCompactSupport χ →
      (∀ y, χ y ≤ (cube x m').indicator 1 y) →
    TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ y, χ y * (ν.1 * ‖(g ν ω).2 y‖ ^ 2))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ y, χ y ∂μθ ω) →
    ∀ (n k : ℤ) (_ : (k₁ : ℤ) ≤ k) (_ : k ≤ m' - n - kin) (hkn : 2 ≤ m' - k + 2 - n),
    ∃ G : Set (ℤ → ShellField d), M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
      ∀ ω ∈ G, η < ∫ y, χ y ∂μθ ω → ∀ e' : Vec d, vecNorm e' = 1 →
        ENNReal.ofReal (c₂ ^ p * (Real.sqrt γ * (3 : ℝ) ^ (-((d + γ) * m')) * η) ^ (p / 2)) *
            inviscidStructureFn M e' p (m' - k + 2 - n) hkn ≤
          ENNReal.ofReal (cellAvg (cellIndex d n m') fun z ↦
            vecNorm (cubeFaceGrad (x + latticePt n z) n (θ ω)) ^ p) := by
  obtain ⟨cflat, c₀, c₂, C₁, C₆, γ₁, k₀, hcf, hc₀, hc₂, hC₁, hC₆, hγ₁, hγ₁', H₁⟩ :=
    viscousResolvent_lowerBound_translate d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, -, H₂⟩ := ae_tendstoLocallyUniformly_viscousResolvent d hd cstar hcstar.1
  obtain ⟨γ₃, hγ₃, H₃⟩ := exjoin_structure_limit d hd cstar hcstar
  refine ⟨cflat, c₀, c₂, C₁, C₆, min γ₁ (min γ₂ γ₃), hcf, hc₀, hc₂, hC₁, hC₆,
    lt_min hγ₁ (lt_min hγ₂ hγ₃),
    (min_le_left _ _).trans hγ₁', ?_⟩
  intro γ hγ hle m' η lam hη hlam f hfc hf0 hf
  simp only [le_min_iff] at hle
  let f2 := MemLp.toLp f (hf.restrict (Set.univ : Set (Vec d)))
  obtain ⟨B, -, hB⟩ := exists_ae_abs_toLp_le hfc hf0 (hf.restrict (Set.univ : Set (Vec d)))
  have hf2 : ∀ᵐ y, |f2 y| ≤ B := (ae_restrict_iff' .univ).1 hB |>.mono fun _ h ↦ h trivial
  obtain ⟨k₁, -, H₁⟩ := H₁ γ hγ hle.1 m' η lam B ‖f2‖ hη hlam
  refine ⟨k₁, ?_⟩
  intro M hM hrot p hp hpc kin θ μθ g hθ hg x χ hχ hχs hχU hlim n k hk hk' hkn
  have hp0 : 0 < p := by linarith only [hp]
  have hh : (0 : ℝ) < blockLength κ γ := by
    have h0 : (0 : ℤ) ≤ blockLength κ γ :=
      Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
    refine lt_of_le_of_ne (by exact_mod_cast h0) fun h ↦ ?_
    rw [← h, mul_zero, Real.zero_rpow (by norm_num), mul_zero] at hpc
    linarith only [hp, hpc]
  have hP := ivbridge_shellLaw M hM hcstar.1
  have hneg := Shell.measurePreserving_negate hP
  -- the sequence of viscosities, with small molecular ratio
  have : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  obtain ⟨ν, hν, hνlim⟩ := hlim.exists_seq_tendsto_ae'
  have hν' : Tendsto (fun j ↦ (ν j : ℝ)) atTop (𝓝[>] 0) := tendsto_comap_iff.1 hν
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 ((hν.eventually
    ((Zero.qizero_tendsto_molecularRatio γ cstar (n + 2)).eventually
      (gt_mem_nhds (one_div_pos.2 hh)))))
  have hkn' : n + 2 ≤ m' - k + 2 := by omega
  choose! G hG HG using fun j (hj : j₀ ≤ j) ↦
    H₁ { M with nu := (ν j).1, nu_pos := (ν j).2 } hM hrot p hp hpc n (hj₀ j hj).le x k hk hk' hkn'
  set Q : (ℤ → ShellField d) → Prop := fun ω ↦ η < ∫ y, χ y ∂μθ ω → ∀ e' : Vec d, vecNorm e' = 1 →
    ENNReal.ofReal (c₂ ^ p * (Real.sqrt γ * (3 : ℝ) ^ (-((d + γ) * m')) * η) ^ (p / 2)) *
        inviscidStructureFn M e' p (m' - k + 2 - n) hkn ≤
      ENNReal.ofReal (cellAvg (cellIndex d n m') fun z ↦
        vecNorm (cubeFaceGrad (x + latticePt n z) n (θ ω)) ^ p) with hQ
  -- the limit for one sample
  have key : ∀ᵐ ω ∂M.P.toMeasure, (∃ᶠ j in atTop, ShellField.negateSequence ω ∈ G j) → Q ω := by
    filter_upwards [hθ, hg, hνlim, hneg.quasiMeasurePreserving.ae (H₂ γ hγ hle.2.1 M.P hP)]
      with ω ⟨hθc, hθe⟩ ⟨hω, hgω⟩ hdis ⟨_, hres⟩ hfr hηω e' he'
    obtain ⟨θ₀, v, hθ₀, hθ₀e, -, hv, hvθ, -⟩ := hres lam hlam f hfc hf0 hf
    have hθθ : θ ω = θ₀ := Continuous.ae_eq_iff_eq volume hθc hθ₀ |>.1 (hθe.trans hθ₀e.symm)
    have hvθ' : TendstoLocallyUniformly (fun j ↦ v (ν j)) θ₀ atTop := fun s hs y ↦ by
      obtain ⟨t, ht, h⟩ := hvθ s hs y
      exact ⟨t, ht, hν'.eventually h⟩
    have hface (j : ℕ) (c : Vec d) : cubeFaceGrad c n (v (ν j)) =
        volumeAverageVec (cube c n) fun y ↦ WithLp.ofLp ((g (ν j) ω).2 y) := by
      obtain ⟨w, hw₁, hw₂⟩ := exists_h1Function_viscousResolvent (hgω (ν j))
      rw [exlocal_faceGrad_eq c n (w.restrict (TwoLevel.isBox_cube c n).isDomain.1
        (Set.subset_univ _)) (hv (ν j)).1]
      · exact congrArg _ hw₂
      · exact ae_restrict_of_ae ((EventuallyEq.of_eq hw₁).trans ((hv (ν j)).2.2 _ (hgω (ν j))))
    have hR := (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_cellAvg_cubeFaceGrad (fun j ↦ (hv (ν j)).1) hθ₀ hvθ' x n m' hp0.le)
    have hS := ((H₃ γ hγ.1 hle.2.2 M hM hrot e' he' p hp0 (m' - k + 2) n hkn').comp hν)
    have hL := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (c₂ ^ p *
      (Real.sqrt γ * (3 : ℝ) ^ (-((d + γ) * m')) * η) ^ (p / 2))) hS (.inr ENNReal.ofReal_ne_top)
    rw [hθθ]
    refine le_of_tendsto_of_tendsto_of_frequently hL hR ?_
    refine (hfr.and_eventually ((hdis.eventually (lt_mem_nhds hηω)).and
      (eventually_ge_atTop j₀))).mono
      fun j ⟨hj, hηj, hj₀⟩ ↦ ?_
    have h := HG j hj₀ _ hj hω f2 (g (ν j) ω) hf2 le_rfl (hgω (ν j))
      (hηj.le.trans (integral_test_le (TwoLevel.isBox_cube x m').isDomain.1.measurableSet hχU hχ
        hχs _ (ν j).2.le)) e' he'
    simp only [Function.comp_apply, hface]
    exact h
  refine ⟨{ω | Q ω}, ?_, fun ω hω ↦ hω⟩
  refine (measure_mono_ae (t := ShellField.negateSequence ⁻¹' ⋃ N, ⋂ j, ⋂ (_ : N ≤ j),
    (G j)ᶜ) ?_).trans ?_
  · filter_upwards [key] with ω h hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 fun h' ↦ hω (h h'))
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 hN⟩
  · refine (Measure.le_map_apply hneg.measurable.aemeasurable _).trans ?_
    rw [hneg.map_eq]
    exact ivbal_measure_liminf_le (S := fun j ↦ (G j)ᶜ) (n₀ := j₀) hG

end ScalarMultifractal.Forced
