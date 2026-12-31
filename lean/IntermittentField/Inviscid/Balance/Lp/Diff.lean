module

public import IntermittentField.Inviscid.Balance.Flux.Defs
import IntermittentField.Inviscid.Balance.Flux.Norm
import IntermittentField.Inviscid.Negative.Cells
import IntermittentField.Inviscid.Negative.Path.Cauchy
import IntermittentField.Inviscid.Negative.Reg.Carrier
import IntermittentField.Inviscid.Negative.Path.Solution
import IntermittentField.Inviscid.PreA.Affine

/-!
# Pathwise bounds for two viscosities (Lemma 7.3, (e.inv.cauchy) and (e.inv.potential))

`sections/07-inviscid.tex:164-182`. For `ν, μ > 0` with `K_{a,ν}, K_{a,μ} < ∞` and any slope `ξ`, with
`ρ_ν = K_{a,ν}^{1/2} R_ν` (`ivbalRoot`) and `Δ = ‖u^ν - u^μ‖_{L^∞(D)}` (`ivbalDiff`):
`‖𝟙_D ∂_i(u^ν - u^μ)‖_{H^{-s₀}} ≤ t` with `t = (C₁(ρ_ν + ρ_μ)|ξ|)^{1-θ}(2πΔ)^θ` (`ivbalT`), the lift
`‖𝟙_D (u^ν - u^μ)‖_{H^{1-s₀}} ≤ Δ + √d t`, and `‖𝟙_D ∂_i u^ν‖_{H^{-s₀}} ≤ C₀ ρ_ν |ξ| + |ξ|C₂` (`ivbal_diff_bounds`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

local notation "D" => cube (0 : Vec d) 0

/-- `ρ_ν = K_{a,ν}^{1/2} R_ν`; here at `a = ivbalExp M = 9γ/8`. -/
@[expose] noncomputable def ivbalRoot (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    ℝ :=
  Real.sqrt (ivcoarse_K M a ν ω).toReal * ivpre_R M ν ω

/-- `‖u^ν - u^μ‖_{L^∞(D)}`. -/
@[expose] noncomputable def ivbalDiff (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ ivlim_sol 0 ξ ω ν x - ivlim_sol 0 ξ ω μ x) ⊤ (volume.restrict D)

/-- The bound `(C(ρ_ν + ρ_μ)|ξ|)^{1-θ} (2πΔ)^θ` of (e.inv.cauchy). -/
@[expose] noncomputable def ivbalT (M : ABKModel d) (C : ℝ) (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (ξ : Vec d) : ℝ :=
  (C * ((ivbalRoot M (ivbalExp M) ν ω + ivbalRoot M (ivbalExp M) μ ω) * vecNorm ξ)) ^ (1 - ivbalTheta M.gamma) *
    (2 * Real.pi * (ivbalDiff ν μ ω ξ).toReal) ^ ivbalTheta M.gamma

theorem ivbalDiff_ne_top (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ivbalDiff ν μ ω ξ ≠ ⊤ :=
  (((ivpre_maxPrinciple ν ω ξ).1).sub ((ivpre_maxPrinciple μ ω ξ).1)).eLpNorm_lt_top.ne

theorem ivbalRoot_nonneg (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    0 ≤ ivbalRoot M a ν ω :=
  mul_nonneg (Real.sqrt_nonneg _) (by linarith [ivpre_one_le_R M ν ω])

theorem ivbalT_nonneg (M : ABKModel d) {C : ℝ} (hC : 0 ≤ C) (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (ξ : Vec d) : 0 ≤ ivbalT M C ν μ ω ξ := by
  have := ivbalRoot_nonneg M (ivbalExp M) ν ω
  have := ivbalRoot_nonneg M (ivbalExp M) μ ω
  have : 0 ≤ vecNorm ξ := by unfold vecNorm; positivity
  have := ENNReal.toReal_nonneg (a := ivbalDiff ν μ ω ξ)
  unfold ivbalT
  positivity

omit [NeZero d] in
theorem ivbal_vecNorm_apply_le (ξ : Vec d) (i : Fin d) : |ξ i| ≤ vecNorm ξ := by
  have := PiLp.norm_apply_le (WithLp.toLp 2 ξ) i
  simpa [vecNorm] using this

omit [NeZero d] in
/-- `‖w‖_{L²(D)} ≤ ‖g‖_{L^∞(D)}` for `w` a.e. equal to `g` on the unit cube. -/
theorem ivbal_L2_le (f : H1Function D) (g : Vec d → ℝ) (hg : f.toFun =ᵐ[volume.restrict D] g)
    (hfin : eLpNorm g ⊤ (volume.restrict D) ≠ ⊤) :
    ‖f.toScalarL2‖ ≤ (eLpNorm g ⊤ (volume.restrict D)).toReal := by
  have hvol : (volume.restrict D) Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, ivneg_cube_volume]; simp
  have h2 : eLpNorm f.toScalarL2 2 (volume.restrict D) = eLpNorm g 2 (volume.restrict D) :=
    eLpNorm_congr_ae ((H1Function.coeFn_toScalarL2 f).trans hg)
  have hle : eLpNorm g 2 (volume.restrict D) ≤ eLpNorm g ⊤ (volume.restrict D) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict D) (p := 2) (q := ⊤)
      (by simp) (f := g) ?_
    · simpa [hvol] using this
    · exact (f.memL2.aestronglyMeasurable).congr hg
  rw [Lp.norm_def, h2]
  exact ENNReal.toReal_mono hfin hle

/-- **Pathwise bounds for two viscosities** (07:164-182): `(e.inv.cauchy)`, `(e.inv.lift)` and `(e.inv.negative)`
for `ν, μ` and any slope, with constants depending only on `d, γ`. -/
theorem ivbal_diff_bounds (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ ∀ (ν μ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d),
      ivcoarse_K M (ivbalExp M) ν ω ≠ ⊤ → ivcoarse_K M (ivbalExp M) μ ω ≠ ⊤ →
      (∀ i, HasSobolevNormLE (-(3 * M.gamma / 4)) (Set.indicator D fun x ↦
        ivbalGrad ν ω ξ x i - ivbalGrad μ ω ξ x i) (ivbalT M C1 ν μ ω ξ)) ∧
      HasSobolevNormLE (1 - 3 * M.gamma / 4) (Set.indicator D fun x ↦
        ivlim_sol 0 ξ ω ν x - ivlim_sol 0 ξ ω μ x)
        ((ivbalDiff ν μ ω ξ).toReal + Real.sqrt d * ivbalT M C1 ν μ ω ξ) ∧
      ∀ i, HasSobolevNormLE (-(3 * M.gamma / 4)) (Set.indicator D fun x ↦ ivbalGrad ν ω ξ x i)
        (C0 * (ivbalRoot M (ivbalExp M) ν ω * vecNorm ξ) + vecNorm ξ * C2) := by
  have hDm := (cube_isDomain (0 : Vec d) 0).1.measurableSet
  set γ := M.gamma
  set θ := ivbalTheta γ with hθ
  have hθ0 : 0 < θ := div_pos (by linarith [hγ.1]) (by linarith [hγ.2])
  have hθ1 : θ < 1 := (div_lt_one (by linarith [hγ.2])).2 (by linarith [hγ.1])
  have hs : 3 * γ / 4 = 5 * γ / 8 + θ * (1 - 5 * γ / 8) := by
    have hne : (1 - 5 * γ / 8) ≠ 0 := (by linarith [hγ.2] : (0 : ℝ) < 1 - 5 * γ / 8).ne'
    rw [hθ, ivbalTheta, div_mul_cancel₀ _ hne]; ring
  obtain ⟨C0, hC0, h0⟩ := ivneg_negative_zero (d := d) (s := 3 * γ / 4) (a := ivbalExp M)
    (by linarith [hγ.1]) (by linarith [hγ.2]) (by rw [ivbalExp]; linarith [hγ.1])
  obtain ⟨C1, hC1, hc⟩ := ivneg_cauchy (d := d) (s₁ := 5 * γ / 8) (s := 3 * γ / 4) (a := ivbalExp M) (θ := θ)
    (by linarith [hγ.1]) (by linarith [hγ.2]) (by rw [ivbalExp]; linarith [hγ.1]) hθ0 hθ1 hs
  have hmem : MemLp (Set.indicator D fun _ ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 hDm 1 (Or.inr (cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top.ne)
  obtain ⟨C2, hC2⟩ := ivflux_hasSobolevNormLE_of_memLp (s := -(3 * γ / 4)) (by linarith [hγ.1]) hmem
  refine ⟨C0, C1, |C2|, hC0, hC1, abs_nonneg _, fun ν μ ω ξ hKν hKμ ↦ ?_⟩
  obtain ⟨Uν, Wν, hsolν, hfnν, hgradν, hfUν, hgaeν⟩ := ivneg_affine_solution ν ω ξ
  obtain ⟨Uμ, Wμ, hsolμ, hfnμ, hgradμ, hfUμ, hgaeμ⟩ := ivneg_affine_solution μ ω ξ
  have hRν := ivbalRoot_nonneg M (ivbalExp M) ν ω
  have hRμ := ivbalRoot_nonneg M (ivbalExp M) μ ω
  have hvn : 0 ≤ vecNorm ξ := by unfold vecNorm; positivity
  -- the gradient of the zero-trace parts
  have hgν : ∀ᵐ x ∂volume.restrict D, ivbalGrad ν ω ξ x = ξ + Wν.toH1Function.grad x := by
    filter_upwards [hgaeν] with x h1
    exact h1.symm.trans (hgradν x)
  have hgμ : ∀ᵐ x ∂volume.restrict D, ivbalGrad μ ω ξ x = ξ + Wμ.toH1Function.grad x := by
    filter_upwards [hgaeμ] with x h1
    exact h1.symm.trans (hgradμ x)
  have hsubg : (Wν - Wμ).toH1Function.grad = fun x ↦ Wν.toH1Function.grad x - Wμ.toH1Function.grad x := by
    change (Wν.toH1Function - Wμ.toH1Function).grad = _
    rw [H1Function.sub_grad]
  have hWae : (Wν - Wμ).toH1Function.toFun =ᵐ[volume.restrict D]
      fun x ↦ ivlim_sol 0 ξ ω ν x - ivlim_sol 0 ξ ω μ x := by
    filter_upwards [hfUν, hfUμ] with x h1 h2
    have hW : (Wν - Wμ).toH1Function.toFun x = Wν.toH1Function.toFun x - Wμ.toH1Function.toFun x := by
      change (Wν.toH1Function - Wμ.toH1Function).toFun x = _
      rw [H1Function.sub_toFun]
    rw [hW]
    change _ = ivlim_sol 0 ξ ω ν x - ivlim_sol 0 ξ ω μ x
    have h1' : ivlim_sol 0 ξ ω ν x = Uν.toFun x := h1.symm
    have h2' : ivlim_sol 0 ξ ω μ x = Uμ.toFun x := h2.symm
    rw [h1', h2', hfnν x, hfnμ x]; ring
  have hL2 : ‖(Wν - Wμ).toH1Function.toScalarL2‖ ≤ (ivbalDiff ν μ ω ξ).toReal :=
    ivbal_L2_le _ _ hWae (ivbalDiff_ne_top ν μ ω ξ)
  have hb i : HasSobolevNormLE (-(3 * γ / 4)) (Set.indicator D fun x ↦ (Wν - Wμ).toH1Function.grad x i)
      (ivbalT M C1 ν μ ω ξ) := by
    have hb := hc M ν μ ω ξ hKν hKμ Uν Wν Uμ Wμ hsolν hgradν hgaeν hsolμ hgradμ hgaeμ i
    refine ivreg_hasSobolevNormLE_le hb ?_
    simp only [ivbalT, ivbalRoot]
    gcongr
  refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · refine ivflux_hasSobolevNormLE_congr (hb i) ?_
    filter_upwards [(ae_restrict_iff' hDm).1 (hgν.and hgμ)] with x hx
    by_cases hxD : x ∈ D
    · obtain ⟨h1, h2⟩ := hx hxD
      simp [Set.indicator_of_mem hxD, hsubg, h1, h2]
    · simp [Set.indicator_of_notMem hxD]
  · have h := ivneg_lift hDm (cube_isDomain (0 : Vec d) 0).2.1 (by linarith [hγ.1] : 0 ≤ 3 * γ / 4)
      (Wν - Wμ) (fun _ ↦ ivbalT M C1 ν μ ω ξ) hb
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (ivbalT_nonneg M hC1 ν μ ω ξ)] at h
    exact ivflux_hasSobolevNormLE_congr (ivreg_hasSobolevNormLE_le h (add_le_add_left hL2 _))
      ((ae_eq_restrict_iff_indicator_ae_eq hDm).1 hWae)
  · have h3 := ivreg_hasSobolevNormLE_lin (1 : ℝ) (ξ i) (h0 M ν ω ξ hKν Uν Wν hsolν hgradν hgaeν i) hC2
    refine ivflux_hasSobolevNormLE_congr (ivreg_hasSobolevNormLE_le h3 ?_) ?_
    · have := ivbal_vecNorm_apply_le ξ i
      have := le_abs_self C2
      simp only [abs_one, one_mul, ivbalRoot]
      nlinarith [abs_nonneg (ξ i), abs_nonneg C2]
    · filter_upwards [(ae_restrict_iff' hDm).1 hgν] with x hx
      by_cases hxD : x ∈ D
      · have h1 := hx hxD
        simp [Set.indicator_of_mem hxD, h1, add_comm]
      · simp [Set.indicator_of_notMem hxD]

end IntermittentField
