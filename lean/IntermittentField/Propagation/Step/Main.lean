module

public import IntermittentField.Propagation.Step.Core
public import IntermittentField.Propagation.Semigroup.Norm
public import IntermittentField.Frozen.Defs.designLaw
public import IntermittentField.Frozen.Defs.designPairLaw
public import IntermittentField.Frozen.Defs.generator
public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Frozen.Defs.structureFn
import IntermittentField.Frozen.designAverage_eq_integral_designLaw
import IntermittentField.Frozen.isProbabilityMeasure_designPairLaw
import IntermittentField.Propagation.Step.Final
import IntermittentField.Propagation.Step.StatHyp
import AnomalousScaling.Frozen.neZero_of_model

/-! # The one-step estimate: the final statement `pgstep_one_step` (Proposition 4.5, `04:105`–`04:141`)

`(e.prop.step)` for `N = 1` (`designLaw`, `f` on `Fin r → Mat d`, `𝓛 = generator`) and `N = 2`
(`designPairLaw`, `f` on two copies, `𝓛 = pgsemiL`), in the shape of `designAverage_one_block` (the `ℝ≥0∞`
form, any design with marginal constant `K`, no uniformity, `γ ≤ γ₀`): from `pgstep_one_step_core` (`r ≠ 0`,
finite structure functions) by the cases `r = 0`, `‖f‖* = 0` and an infinite structure function, and the
identification of the design averages with the `Measure.pi` means of `Final`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

/-- The `ℝ≥0∞` form of a real bound `|x| ≤ q (S + S')`, where `x = 0` if `q = 0` (an infinite structure
function is then harmless). -/
private theorem pgstep_final_wrap {x q : ℝ} {S S' : ℝ≥0∞} (hq : 0 ≤ q) (h0 : q = 0 → x = 0)
    (h1 : S ≠ ⊤ → S' ≠ ⊤ → |x| ≤ q * (S.toReal + S'.toReal)) :
    ENNReal.ofReal |x| ≤ ENNReal.ofReal q * (S + S') := by
  rcases hq.eq_or_lt with hq0 | hq0
  · simp [h0 hq0.symm]
  by_cases hS : S = ⊤ ∨ S' = ⊤
  · have : S + S' = ⊤ := by rcases hS with h | h <;> simp [h]
    rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.2 hq0).ne']
    exact le_top
  rw [not_or] at hS
  rw [← ENNReal.ofReal_toReal hS.1, ← ENNReal.ofReal_toReal hS.2, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hq]
  exact ENNReal.ofReal_le_ofReal (h1 hS.1 hS.2)

/-- For `r = 0` or `‖f‖* = 0`, `f` is constant and `𝓛f = 0`. -/
private theorem pgstep_final_degenerate (hN : N ≤ 2) {f : (Fin N → Fin r → Mat d) → ℝ} (hfn : pgsemiNorm f ≠ ⊤)
    (h : r = 0 ∨ (pgsemiNorm f).toReal = 0) : (∃ c, ∀ V, f V = c) ∧ ∀ V, pgsemiL f V = 0 := by
  obtain ⟨Cg, -, hgen⟩ := pgsemi_generator_le d
  rcases h with rfl | h
  · exact ⟨⟨f 0, fun V ↦ pgstep_zero_const f V 0⟩, pgsemiL_zero_r f⟩
  · exact ⟨⟨0, fun V ↦ abs_nonpos_iff.1 ((pgsemi_abs_le_norm hfn V).trans h.le)⟩,
      fun V ↦ abs_nonpos_iff.1 ((hgen hN hfn V).trans (by rw [h, mul_zero]))⟩

private theorem pgstep_final_meas {G : (Fin N → Fin r → Mat d) → ℝ} (hG : Continuous G) : Measurable G := by
  have : BorelSpace (Fin N → Fin r → Mat d) := inferInstance
  exact hG.measurable

/-- The three design means of the core bound, identified with the `Measure.pi` means of `Final`. -/
private theorem pgstep_final_lhs (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (D : Design d r)
    {L' L m : ℤ} (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hN : N ≤ 2)
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤) (ρ : ℝ) :
    (∫ ω, pgstepAvg D L' L m (fun _ x T ↦ f (pgcopy (pgstepTuple M D m 0 (meanFactor M m) x T) ω))
            ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) -
        ∫ ω, pgstepAvg D L' L m (fun i x T ↦
            f (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) (meanFactor M L) x T) ω))
            ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) -
        ρ * ∫ ω, pgstepAvg D L' L m (fun i x T ↦
            pgsemiL f (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) (meanFactor M L) x T) ω))
            ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure)) =
      (∫ ω, cellAvg (cellIndex d D.ambient (m - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        f (pgcopy (pgstepTuple M D m 0 (meanFactor M m) x T) ω)) ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure)) -
      (∫ ω, cellAvg (cellIndex d D.ambient (L - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        f (pgcopy (pgstepTuple M D L 0 (meanFactor M L) x T) ω)) ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure)) -
      ρ * ∫ ω, cellAvg (cellIndex d D.ambient (L - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        pgsemiL f (pgcopy (pgstepTuple M D L 0 (meanFactor M L) x T) ω))
          ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) := by
  obtain ⟨Cg, -, hgen⟩ := pgsemi_generator_le d
  have h1 := pgstep_stat_copies d hd cstar γ hcstar M hM hRot D hs (meanFactor M L)
    (pgstep_final_meas hf.continuous) (fun V ↦ pgsemi_abs_le_norm hfn V)
  have h2 := pgstep_stat_copies d hd cstar γ hcstar M hM hRot D hs (meanFactor M L)
    (pgstep_final_meas (pgsemiL_continuous hf)) (fun V ↦ hgen hN hfn V)
  have h0 : ∫ ω, pgstepAvg D L' L m (fun _ x T ↦ f (pgcopy (pgstepTuple M D m 0 (meanFactor M m) x T) ω))
        ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) = ∫ ω, cellAvg (cellIndex d D.ambient (m - 2))
          (fun x ↦ ∑ T, (D.law T).toReal * f (pgcopy (pgstepTuple M D m 0 (meanFactor M m) x T) ω))
          ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) := by
    congr 1
    funext ω
    exact pgstep_avg_const D hs (fun x T ↦ f (pgcopy (pgstepTuple M D m 0 (meanFactor M m) x T) ω))
  rw [h0, h1, h2]

/-- **The one step, final statement** (Proposition 4.5, `04:105`–`04:141`, `(e.prop.step)`), `N ∈ {1, 2}`:
for one copy `⟨f⟩_s = ∫ g d(designLaw)` with `f(𝐔) = g(U₁)` and `𝓛f = generator g`; for two copies
`⟨f⟩_s = ∫ f(U, U') d(designPairLaw)`. -/
theorem pgstep_one_step (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
    ∀ e' : Vec d, vecNorm e' = 1 →
    ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.HasMarginalConstant K →
      (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * blockLength κ γ ≤ m →
    ∀ (hDm : D.ambient + 2 ≤ m) (hDL : D.ambient + 2 ≤ m - blockLength κ γ)
      (hL : ∀ j, D.slot j + 2 ≤ m - blockLength κ γ)
      (hL' : ∀ j, D.slot j + 2 ≤ m - blockLength κ γ - j₀ * blockLength κ γ),
    (∀ g : (Fin r → Mat d) → ℝ, ContDiff ℝ 4 g →
      pgsemiNorm (fun W : Fin 1 → Fin r → Mat d ↦ g (W 0)) ≠ ⊤ →
      ENNReal.ofReal |∫ U, g U ∂designLaw M D m hDm - ∫ U, g U ∂designLaw M D (m - blockLength κ γ) hDL -
          Real.log (profile M.nu γ cstar m / profile M.nu γ cstar (m - blockLength κ γ)) *
            ∫ U, generator g U ∂designLaw M D (m - blockLength κ γ) hDL| ≤
        ENNReal.ofReal (C * K * (pgsemiNorm (fun W : Fin 1 → Fin r → Mat d ↦ g (W 0))).toReal * γ) *
          ∑ j, (structureFn M e' 2 (m - blockLength κ γ) (D.slot j) (hL j) +
            structureFn M e' 2 (m - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j))) ∧
    (∀ f : (Fin 2 → Fin r → Mat d) → ℝ, ContDiff ℝ 4 f → pgsemiNorm f ≠ ⊤ →
      ENNReal.ofReal |∫ U, f ![U.1, U.2] ∂designPairLaw M D m hDm -
          ∫ U, f ![U.1, U.2] ∂designPairLaw M D (m - blockLength κ γ) hDL -
          Real.log (profile M.nu γ cstar m / profile M.nu γ cstar (m - blockLength κ γ)) *
            ∫ U, pgsemiL f ![U.1, U.2] ∂designPairLaw M D (m - blockLength κ γ) hDL| ≤
        ENNReal.ofReal (C * K * (pgsemiNorm f).toReal * γ) *
          ∑ j, (structureFn M e' 2 (m - blockLength κ γ) (D.slot j) (hL j) +
            structureFn M e' 2 (m - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j))) := by
  obtain ⟨Hstar, hH, J₁, hcore⟩ := pgstep_one_step_core d hd cstar hcstar κ hκ
  obtain ⟨Cg, hCg, hgen⟩ := pgsemi_generator_le d
  refine ⟨Hstar, hH, J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, γ₀, hγ₀, H⟩ := hcore J j₀ j₁ hJ hJ1 hj₀ hj₁
  refine ⟨|C| + 1, γ₀, hγ₀, fun R hR γ hγ hγle hHR M hM hRot nflat hflat m hm e' he' r D K hK hnf hamb hDm hDL hL hL' ↦ ?_⟩
  have := neZero_of_model M
  have hc := H R hR γ hγ hγle hHR M hM hRot nflat hflat m hm
  have hh0 : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hj0 : (0 : ℤ) ≤ j₀ * blockLength κ γ := by positivity
  have hs : D.ambient + 2 ≤ m - blockLength κ γ - j₀ * blockLength κ γ ∧
      m - blockLength κ γ - j₀ * blockLength κ γ ≤ m - blockLength κ γ ∧ m - blockLength κ γ ≤ m := by
    have : (0 : ℤ) ≤ J * blockLength κ γ := by positivity
    refine ⟨?_, by omega, by omega⟩
    have : (j₁ : ℤ) * blockLength κ γ = j₀ * blockLength κ γ + J * blockLength κ γ + blockLength κ γ := by
      rw [hj₁]; push_cast; ring
    omega
  have hc0 : 0 < |C| + 1 := by positivity
  have hK1 : 1 ≤ K := hK.1
  -- the real bound for `r ≠ 0`, finite structure functions
  have key : ∀ {N : ℕ}, (N = 1 ∨ N = 2) → ∀ f : (Fin N → Fin r → Mat d) → ℝ, ContDiff ℝ 4 f →
      pgsemiNorm f ≠ ⊤ → r ≠ 0 →
      (∑ j, structureFn M e' 2 (m - blockLength κ γ) (D.slot j) (hL j)) ≠ ⊤ →
      (∑ j, structureFn M e' 2 (m - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j)) ≠ ⊤ →
      |(∫ ω, cellAvg (cellIndex d D.ambient (m - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        f (pgcopy (pgstepTuple M D m 0 (meanFactor M m) x T) ω)) ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure)) -
      (∫ ω, cellAvg (cellIndex d D.ambient (m - blockLength κ γ - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        f (pgcopy (pgstepTuple M D (m - blockLength κ γ) 0 (meanFactor M (m - blockLength κ γ)) x T) ω))
          ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure)) -
      Real.log (profile M.nu γ cstar m / profile M.nu γ cstar (m - blockLength κ γ)) *
        ∫ ω, cellAvg (cellIndex d D.ambient (m - blockLength κ γ - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
          pgsemiL f (pgcopy (pgstepTuple M D (m - blockLength κ γ) 0 (meanFactor M (m - blockLength κ γ)) x T) ω))
          ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure)| ≤
      (|C| + 1) * K * (pgsemiNorm f).toReal * γ *
        ((∑ j, structureFn M e' 2 (m - blockLength κ γ) (D.slot j) (hL j)).toReal +
          (∑ j, structureFn M e' 2 (m - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j)).toReal) := by
    intro N hN f hf hfn hr h1 h2
    rw [← pgstep_final_lhs d hd cstar γ hcstar M hM hRot D hs (by omega) hf hfn]
    have hcc := hc e' he' r D K hK hr hnf hamb hL hL' h1 h2 hN f hf hfn
    simp only [Int.cast_sub] at hcc
    refine hcc.trans ?_
    have : 0 ≤ (pgsemiNorm f).toReal * γ * ((∑ j, structureFn M e' 2 (m - blockLength κ γ) (D.slot j) (hL j)).toReal +
        (∑ j, structureFn M e' 2 (m - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j)).toReal) := by
      positivity
    nlinarith [abs_nonneg C, le_abs_self C, mul_nonneg (by linarith : (0 : ℝ) ≤ K) this]
  have hK0 : 0 < K := by linarith
  have fin : ∀ {N : ℕ}, (N = 1 ∨ N = 2) → ∀ F : (Fin N → Fin r → Mat d) → ℝ, ContDiff ℝ 4 F →
      pgsemiNorm F ≠ ⊤ → ∀ x : ℝ,
      x = (∫ ω, cellAvg (cellIndex d D.ambient (m - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        F (pgcopy (pgstepTuple M D m 0 (meanFactor M m) x T) ω)) ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure)) -
      (∫ ω, cellAvg (cellIndex d D.ambient (m - blockLength κ γ - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
        F (pgcopy (pgstepTuple M D (m - blockLength κ γ) 0 (meanFactor M (m - blockLength κ γ)) x T) ω))
          ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure)) -
      Real.log (profile M.nu γ cstar m / profile M.nu γ cstar (m - blockLength κ γ)) *
        ∫ ω, cellAvg (cellIndex d D.ambient (m - blockLength κ γ - 2)) (fun x ↦ ∑ T, (D.law T).toReal *
          pgsemiL F (pgcopy (pgstepTuple M D (m - blockLength κ γ) 0 (meanFactor M (m - blockLength κ γ)) x T) ω))
          ∂(Measure.pi fun _ : Fin N ↦ M.P.toMeasure) →
      ((r = 0 ∨ (pgsemiNorm F).toReal = 0) → x = 0) →
      ENNReal.ofReal |x| ≤ ENNReal.ofReal ((|C| + 1) * K * (pgsemiNorm F).toReal * γ) *
        ∑ j, (structureFn M e' 2 (m - blockLength κ γ) (D.slot j) (hL j) +
          structureFn M e' 2 (m - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j)) := by
    intro N hN F hF hFn x hx hx0
    rw [Finset.sum_add_distrib]
    have hB := ENNReal.toReal_nonneg (a := pgsemiNorm F)
    refine pgstep_final_wrap (by positivity) (fun h ↦ hx0 (Or.inr ?_)) (fun h1 h2 ↦ ?_)
    · by_contra hne
      have : 0 < (pgsemiNorm F).toReal := lt_of_le_of_ne hB (Ne.symm hne)
      exact absurd h (by positivity)
    · by_cases hr : r = 0
      · rw [hx0 (Or.inl hr), abs_zero]; positivity
      · rw [hx]; exact key hN F hF hFn hr h1 h2
  refine ⟨fun g hg hgn ↦ ?_, fun f hf hfn ↦ ?_⟩
  · have hF : ContDiff ℝ 4 (fun W : Fin 1 → Fin r → Mat d ↦ g (W 0)) :=
      hg.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ Fin r → Mat d) 0).contDiff
    have hP := (designAverage_eq_integral_designLaw M D m hDm 0).1
    have hP' := (designAverage_eq_integral_designLaw M D (m - blockLength κ γ) hDL 0).1
    have hmF : Measurable fun W : Fin 1 → Fin r → Mat d ↦ g (W 0) := pgstep_final_meas hF.continuous
    have e1 := pgstep_law_one M D m hDm hmF fun V ↦ pgsemi_abs_le_norm hgn V
    have e2 := pgstep_law_one M D (m - blockLength κ γ) hDL hmF fun V ↦ pgsemi_abs_le_norm hgn V
    have e3 := pgstep_law_one M D (m - blockLength κ γ) hDL (pgstep_final_meas (pgsemiL_continuous hF))
      fun V ↦ hgen (le_of_lt one_lt_two) hgn V
    have e3' : ∫ U, generator g U ∂designLaw M D (m - blockLength κ γ) hDL =
        ∫ U, pgsemiL (fun W : Fin 1 → Fin r → Mat d ↦ g (W 0)) (fun _ ↦ U) ∂designLaw M D (m - blockLength κ γ) hDL :=
      integral_congr_ae (ae_of_all _ fun U ↦ (pgsemi_generator_one (hg.of_le (by norm_num)) (fun _ ↦ U)).symm)
    refine fin (Or.inl rfl) _ hF hgn _ ?_ fun h ↦ ?_
    · rw [e3', e3]; exact congrArg₂ _ (congrArg₂ _ e1 e2) rfl
    · obtain ⟨⟨c, hc⟩, hL0⟩ := pgstep_final_degenerate (le_of_lt one_lt_two) hgn h
      have hg0 : ∀ U, g U = c := fun U ↦ hc (fun _ ↦ U)
      have hl0 : ∀ U, generator g U = 0 := fun U ↦
        ((pgsemi_generator_one (hg.of_le (by norm_num)) (fun _ ↦ U)).symm.trans (hL0 _))
      simp [hg0, hl0]
  · have hP := isProbabilityMeasure_designPairLaw M D m hDm
    have hP' := isProbabilityMeasure_designPairLaw M D (m - blockLength κ γ) hDL
    have e1 := pgstep_law_two M D m hDm (pgstep_final_meas hf.continuous) fun V ↦ pgsemi_abs_le_norm hfn V
    have e2 := pgstep_law_two M D (m - blockLength κ γ) hDL (pgstep_final_meas hf.continuous)
      fun V ↦ pgsemi_abs_le_norm hfn V
    have e3 := pgstep_law_two M D (m - blockLength κ γ) hDL (pgstep_final_meas (pgsemiL_continuous hf))
      fun V ↦ hgen le_rfl hfn V
    refine fin (Or.inr rfl) _ hf hfn _ ?_ fun h ↦ ?_
    · rw [e3, e2, e1]
    · obtain ⟨⟨c, hc⟩, hL0⟩ := pgstep_final_degenerate le_rfl hfn h
      simp [hc, hL0]

end IntermittentField
