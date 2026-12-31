module

public import IntermittentField.Propagation.Step.Sizes
import IntermittentField.Block.Factors.Indep
import IntermittentField.Block.Factors.Fresh
import IntermittentField.Block.Factors.Scales
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Pairs
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.OneBlock
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Block.Objects.Sig
import IntermittentField.Frozen.block_mean_startup
import IntermittentField.Propagation.Step.Stationary
public import IntermittentField.Propagation.Step.Marginal
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Proof.Recurrence.Sampling

/-! # (Lemma 7.2) sizes across one block, continued: `𝐖` and `𝚫`

`04:33–60`, for one copy of the shells (`pgstep_copies_le` of `Marginal.lean` adds the copies). `pgstepW` is
`𝐖 = 𝐗·(Id + 𝐓_z)` (`04:41`).
* `pgstep_size_W` (`Marginal.lean`): `⟨⟨|𝐖|_F²⟩⟩ ≤ K b⁻² c_T d² ∑_j M_L(n_j)`.
* `pgstep_sizes_W`: with the data of `pgstep_sizes`, `⟨⟨|𝐖|²⟩⟩ ≤ C K M_L(𝐧)` and
  `⟨⟨|𝚫|²⟩⟩ ≤ C K γ (M_L(𝐧) + M_{L'}(𝐧))` for `𝚫 = 𝐙 − 𝐖` (`04:42`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
  AnomalousScaling.Proof
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d r : ℕ}

/-- `𝚫_j = 𝐙_j − 𝐖_j = −δ 𝐖_j + (1−δ)(𝐔Σ_j + 𝐑^d_j)` (`04:42`), `δ = 1 − b_L/b_m`, and the bound of its square
by three times the squares of the three terms; `𝐔Σ` is bounded by `𝐑^v + 𝐔Σ`. -/
private theorem pgstep_delta_pt (M : ABKModel d) (D : Design d r) (m L L' : ℤ) {bL bm : ℝ}
    (hbL : bL ≠ 0) (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ)
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : ℤ → ShellField d) :
    ∑ j, matInner (pgstepTuple M D m 0 bm x T ω j - pgstepW M D m L bL i x T ω j)
        (pgstepTuple M D m 0 bm x T ω j - pgstepW M D m L bL i x T ω j) ≤
      3 * (1 - bL / bm) ^ 2 * ∑ j, matInner (pgstepW M D m L bL i x T ω j) (pgstepW M D m L bL i x T ω j) +
      3 * (bL / bm) ^ 2 * ∑ j, (matInner (pgstepRv M D m L L' bL i x T ω j) (pgstepRv M D m L L' bL i x T ω j) +
        matInner (pgstepUSig M D m L L' bL i x T ω j) (pgstepUSig M D m L L' bL i x T ω j)) +
      3 * (bL / bm) ^ 2 * ∑ j, matInner (pgstepRd M D m L L' bL i x T ω j) (pgstepRd M D m L L' bL i x T ω j) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set W := pgstepW M D m L bL i x T ω j
  set U := pgstepUSig M D m L L' bL i x T ω j
  set ρ := pgstepRd M D m L L' bL i x T ω j
  have hZ : pgstepTuple M D m 0 bm x T ω j = (bL / bm) • pgstepTuple M D m 0 bL x T ω j := by
    have := neZero_of_model M
    simp only [pgstepTuple_cell, smul_smul]
    congr 1
    field_simp
  have hρ : pgstepTuple M D m 0 bL x T ω j = W + U + ρ := by
    simp only [ρ, pgstepRd, W, pgstepW]
    abel
  have e : pgstepTuple M D m 0 bm x T ω j - W =
      (-(1 - bL / bm)) • W + (bL / bm) • U + (bL / bm) • ρ := by
    rw [hZ, hρ]
    module
  rw [e]
  refine (gndesc_matInner_add3_le _ _ _).trans ?_
  simp only [pgstep_matInner_smul]
  have hv := gndesc_matInner_self_nonneg (pgstepRv M D m L L' bL i x T ω j)
  nlinarith [sq_nonneg (bL / bm), mul_nonneg (sq_nonneg (bL / bm)) hv]

private theorem pgstep_lintegral_comb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f₁ f₂ f₃ : Ω → ℝ}
    (h₁ : AEMeasurable f₁ μ) (h₂ : AEMeasurable f₂ μ) (n₁ : ∀ ω, 0 ≤ f₁ ω) (n₂ : ∀ ω, 0 ≤ f₂ ω)
    (n₃ : ∀ ω, 0 ≤ f₃ ω) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∫⁻ ω, ENNReal.ofReal (a * f₁ ω + b * f₂ ω + c * f₃ ω) ∂μ =
      ENNReal.ofReal a * ∫⁻ ω, ENNReal.ofReal (f₁ ω) ∂μ + ENNReal.ofReal b * ∫⁻ ω, ENNReal.ofReal (f₂ ω) ∂μ +
        ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (f₃ ω) ∂μ := by
  have m₁ : AEMeasurable (fun ω ↦ ENNReal.ofReal a * ENNReal.ofReal (f₁ ω)) μ :=
    h₁.ennreal_ofReal.const_mul _
  have m₂ : AEMeasurable (fun ω ↦ ENNReal.ofReal b * ENNReal.ofReal (f₂ ω)) μ :=
    h₂.ennreal_ofReal.const_mul _
  simp_rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg ha (n₁ _)) (mul_nonneg hb (n₂ _)))
    (mul_nonneg hc (n₃ _)), ENNReal.ofReal_add (mul_nonneg ha (n₁ _)) (mul_nonneg hb (n₂ _)),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ENNReal.ofReal_mul hc]
  have m₁₂ : AEMeasurable (fun ω ↦ ENNReal.ofReal a * ENNReal.ofReal (f₁ ω) +
      ENNReal.ofReal b * ENNReal.ofReal (f₂ ω)) μ := m₁.add m₂
  rw [lintegral_add_left' m₁₂, lintegral_add_left' m₁, lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem pgstep_aemeasurable_Wavg (M : ABKModel d) (D : Design d r) {L' L m : ℤ}
    (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (b : ℝ) (i : pairIndex d D.ambient L' L m)
    (x : pairCells d D.ambient L' i.1) (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) :
    AEMeasurable (fun ω ↦ ∑ j, matInner (pgstepW M D m L b i.1 x T ω j) (pgstepW M D m L b i.1 x T ω j))
      M.P.toMeasure := by
  refine Finset.aemeasurable_fun_sum _ fun j _ ↦ ?_
  exact gndesc_continuous_matInner_self.measurable.comp_aemeasurable
    (gndesc_aemeasurable_mul ((measurable_pi_apply j).comp_aemeasurable
      (pgstep_aemeasurable_tuple M D b (pgstep_pair_cell_sub hs i x).1 T))
      ((gndesc_aemeasurable_add_sub (μ := M.P.toMeasure) (U := fun _ ↦ (1 : Mat d))
        aemeasurable_const (bkobj_measurable_T M m L _).aemeasurable).1))

private theorem pgstep_aemeasurable_Ravg (M : ABKModel d) (D : Design d r) {L' L m : ℤ}
    (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (b : ℝ) (i : pairIndex d D.ambient L' L m)
    (x : pairCells d D.ambient L' i.1) (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) :
    AEMeasurable (fun ω ↦ ∑ j, (matInner (pgstepRv M D m L L' b i.1 x T ω j) (pgstepRv M D m L L' b i.1 x T ω j) +
      matInner (pgstepUSig M D m L L' b i.1 x T ω j) (pgstepUSig M D m L L' b i.1 x T ω j)))
      M.P.toMeasure := by
  refine Finset.aemeasurable_fun_sum _ fun j _ ↦ ?_
  have hX := (measurable_pi_apply j).comp_aemeasurable
    (pgstep_aemeasurable_tuple M D b (pgstep_pair_cell_sub hs i x).1 T)
  have hU := (measurable_pi_apply j).comp_aemeasurable
    (pgstep_aemeasurable_tuple M D b (pgstep_pair_cell_sub hs i x).2.1 T)
  have hT := (gndesc_aemeasurable_add_sub (μ := M.P.toMeasure) (U := fun _ ↦ (1 : Mat d))
    aemeasurable_const (bkobj_measurable_T M m L (latticePt D.ambient i.1.1)).aemeasurable).1
  have hS := (bkobj_measurable_Sig M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2)).aemeasurable (μ := M.P.toMeasure)
  have hP := (bkobj_measurable_P M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2)).aemeasurable (μ := M.P.toMeasure)
  simp only [pgstepRv, pgstepUSig]
  exact (gndesc_continuous_matInner_self.measurable.comp_aemeasurable
    (gndesc_aemeasurable_add_sub (gndesc_aemeasurable_mul hX hT) (gndesc_aemeasurable_mul hU hP)).2).add
    (gndesc_continuous_matInner_self.measurable.comp_aemeasurable (gndesc_aemeasurable_mul hU hS))

/-- The combination step for `𝚫` (`04:60`): `⟨⟨|𝚫|²⟩⟩ ≤ 3δ² ⟨⟨|𝐖|²⟩⟩ + 3q² ⟨⟨|𝐑^v|² + |𝐔Σ|²⟩⟩ + 3q² ⟨⟨|𝐑^d|²⟩⟩`,
`q = b_L/b_m`, and the three bounds. -/
private theorem pgstep_delta_bound (M : ABKModel d) (D : Design d r) {L' L m : ℤ}
    (hs0 : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {bL bm : ℝ} (hbL0 : bL ≠ 0) {A Cw K γ : ℝ} (hA : 0 ≤ A)
    {SL SL' : ℝ≥0∞} (hδ2 : (1 - bL / bm) ^ 2 ≤ A ^ 2 * γ)
    (hq2 : (bL / bm) ^ 2 ≤ 25 / 9) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hK0 : 0 ≤ K) (hCw0 : 0 ≤ Cw)
    (hW0 : ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepW M D m L bL i x T ω j) (pgstepW M D m L bL i x T ω j)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (Cw * K) * SL)
    (hRv : ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      (matInner (pgstepRv M D m L L' bL i x T ω j) (pgstepRv M D m L L' bL i x T ω j) +
        matInner (pgstepUSig M D m L L' bL i x T ω j) (pgstepUSig M D m L L' bL i x T ω j)))
        ∂M.P.toMeasure ≤ ENNReal.ofReal (A * K * γ) * SL')
    (hRd : ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepRd M D m L L' bL i x T ω j) (pgstepRd M D m L L' bL i x T ω j))
        ∂M.P.toMeasure ≤ ENNReal.ofReal (A * K * γ ^ 2) * SL') :
    ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepTuple M D m 0 bm x T ω j - pgstepW M D m L bL i x T ω j)
        (pgstepTuple M D m 0 bm x T ω j - pgstepW M D m L bL i x T ω j)) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((3 * A ^ 2 * Cw + 17 * A + Cw) * K * γ) * (SL + SL') := by
  have hn₁ : ∀ ω, 0 ≤ pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepW M D m L bL i x T ω j) (pgstepW M D m L bL i x T ω j) := fun ω ↦
    pgstepAvg_nonneg D fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ gndesc_matInner_self_nonneg _
  have hn₂ : ∀ ω, 0 ≤ pgstepAvg D L' L m fun i x T ↦ ∑ j,
      (matInner (pgstepRv M D m L L' bL i x T ω j) (pgstepRv M D m L L' bL i x T ω j) +
        matInner (pgstepUSig M D m L L' bL i x T ω j) (pgstepUSig M D m L L' bL i x T ω j)) := fun ω ↦
    pgstepAvg_nonneg D fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (gndesc_matInner_self_nonneg _) (gndesc_matInner_self_nonneg _)
  have hn₃ : ∀ ω, 0 ≤ pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepRd M D m L L' bL i x T ω j) (pgstepRd M D m L L' bL i x T ω j) := fun ω ↦
    pgstepAvg_nonneg D fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ gndesc_matInner_self_nonneg _
  have hc := pgstep_lintegral_comb (μ := M.P.toMeasure)
    (pgstep_aemeasurable_avg M D fun i x T ↦ pgstep_aemeasurable_Wavg M D hs0 bL i x T)
    (pgstep_aemeasurable_avg M D fun i x T ↦ pgstep_aemeasurable_Ravg M D hs0 bL i x T) hn₁ hn₂ hn₃
    (a := 3 * (1 - bL / bm) ^ 2) (b := 3 * (bL / bm) ^ 2) (c := 3 * (bL / bm) ^ 2)
    (by positivity) (by positivity) (by positivity)
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
    ((pgstepAvg_mono D fun i x T ↦ pgstep_delta_pt M D m L L' (bm := bm) hbL0 i x T ω).trans
      (pgstepAvg_comb D _ _ _ _ _ _).le)).trans (hc.le.trans ?_)
  have hb0 : 0 ≤ 3 * (bL / bm) ^ 2 := by positivity
  have ha0 : 0 ≤ 3 * (1 - bL / bm) ^ 2 := by positivity
  have hAK : 0 ≤ A * K * γ := by positivity
  calc _ ≤ ENNReal.ofReal (3 * (1 - bL / bm) ^ 2) * (ENNReal.ofReal (Cw * K) * SL) +
        ENNReal.ofReal (3 * (bL / bm) ^ 2) * (ENNReal.ofReal (A * K * γ) * SL') +
        ENNReal.ofReal (3 * (bL / bm) ^ 2) * (ENNReal.ofReal (A * K * γ ^ 2) * SL') :=
        add_le_add (add_le_add (mul_le_mul' le_rfl hW0) (mul_le_mul' le_rfl hRv))
          (mul_le_mul' le_rfl hRd)
    _ = ENNReal.ofReal (3 * (1 - bL / bm) ^ 2 * (Cw * K)) * SL +
        ENNReal.ofReal (3 * (bL / bm) ^ 2 * (A * K * γ) + 3 * (bL / bm) ^ 2 * (A * K * γ ^ 2)) * SL' := by
        rw [add_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul,
          ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul hb0, ← ENNReal.ofReal_mul hb0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((3 * A ^ 2 * Cw + 17 * A + Cw) * K * γ) * SL +
        ENNReal.ofReal ((3 * A ^ 2 * Cw + 17 * A + Cw) * K * γ) * SL' := by
        refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
          (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        · have h1 : 3 * (1 - bL / bm) ^ 2 * (Cw * K) ≤ 3 * (A ^ 2 * γ) * (Cw * K) :=
            mul_le_mul_of_nonneg_right (by linarith only [hδ2]) (by positivity)
          linarith only [h1, hAK, mul_nonneg hCw0 hK0, mul_nonneg hAK hA, mul_nonneg (mul_nonneg hCw0 hK0) hγ0,
            mul_nonneg (mul_nonneg hA hA) (mul_nonneg (mul_nonneg hCw0 hK0) hγ0)]
        · have hγ2 : γ ^ 2 ≤ γ := by nlinarith only [hγ0, hγ1]
          have h2 : 3 * (bL / bm) ^ 2 * (A * K * γ) + 3 * (bL / bm) ^ 2 * (A * K * γ ^ 2) ≤
              25 / 3 * (A * K * γ) + 25 / 3 * (A * K * γ) := by
            have := mul_le_mul_of_nonneg_left hγ2 (mul_nonneg hA hK0)
            nlinarith only [hq2, mul_nonneg hAK hA, this, hAK, sq_nonneg (bL / bm)]
          linarith only [h2, hAK, mul_nonneg (mul_nonneg hCw0 hK0) hγ0,
            mul_nonneg (mul_nonneg (mul_nonneg hA hA) hCw0) (mul_nonneg hK0 hγ0)]
    _ = _ := (mul_add _ _ _).symm

/-- **Lemma 7.2, `𝐖` and `𝚫`** (`04:49–60`) for one copy of the shells, with the setup of `pgstep_sizes`
(`b = b_L`, `𝚫 = 𝐙 − 𝐖` with `𝐙` normalized by `b_m`):
`⟨⟨|𝐖|_F²⟩⟩ ≤ C K M_L(𝐧)` and `⟨⟨|𝚫|_F²⟩⟩ ≤ C K γ (M_L(𝐧) + M_{L'}(𝐧))`. -/
theorem pgstep_sizes_W (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
      haveI := neZero_of_model M
      let h := blockLength κ γ
      let L := m - h
      let L' := L - j₀ * h
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.HasMarginalConstant K →
      (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * h ≤ m → ∀ hL : ∀ j, D.slot j + 2 ≤ L,
      ∀ hD : ∀ j, D.slot j + 2 ≤ L',
        ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
          matInner (pgstepW M D m L (meanFactor M L) i x T ω j)
            (pgstepW M D m L (meanFactor M L) i x T ω j)) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * K) * ∑ j, structureFn M e' 2 L (D.slot j) (hL j) ∧
        ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
          matInner (pgstepTuple M D m 0 (meanFactor M m) x T ω j -
              pgstepW M D m L (meanFactor M L) i x T ω j)
            (pgstepTuple M D m 0 (meanFactor M m) x T ω j -
              pgstepW M D m L (meanFactor M L) i x T ω j)) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * K * γ) *
            (∑ j, structureFn M e' 2 L (D.slot j) (hL j) + ∑ j, structureFn M e' 2 L' (D.slot j) (hD j)) := by
  obtain ⟨Hs, hHs, J₁a, hsz⟩ := pgstep_sizes d hd cstar hcstar κ hκ
  obtain ⟨Hi, hHi, J₁b, hind⟩ := bkfac_indep d hd cstar hcstar κ hκ
  obtain ⟨Hf, hHf, J₁c, hfr⟩ := bkfac_fresh d hd cstar hcstar κ hκ
  obtain ⟨J₁d, hst⟩ := block_mean_startup d hd cstar hcstar κ hκ
  obtain ⟨γt, hγt, hγt1, hthr⟩ := bkfac_threshold hκ.1 (c := 1) one_pos
  refine ⟨max (max Hs Hi) Hf, by simp [hHs], max (max (max J₁a J₁b) J₁c) J₁d,
    fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨Cs, γs, hγs, hs'⟩ := hsz J j₀ j₁ (by omega) hJ1 hj₀ hj₁
  obtain ⟨γi, hγi, hi'⟩ := hind J j₀ j₁ (by omega) hJ1 hj₀ hj₁
  obtain ⟨Cf, γf, hγf, hf'⟩ := hfr J j₀ j₁ (by omega) hJ1 hj₀ hj₁
  obtain ⟨C₂, γ₂, hγ₂, hm'⟩ := hst J j₀ j₁ (by omega) hJ1 hj₀ hj₁
  have hCf := abs_nonneg Cf
  have hCs := abs_nonneg Cs
  set Cw : ℝ := 16 / 9 * (3 + |Cf|) * (d : ℝ) ^ 2 with hCw
  refine ⟨3 * Cs ^ 2 * Cw + 17 * |Cs| + Cw, min (min (min γs γi) (min γf γ₂)) γt,
    lt_min (lt_min (lt_min hγs hγi) (lt_min hγf hγ₂)) hγt, ?_⟩
  intro R hR γ hγ hγle hH M hM hRot nflat hflat m hm
  have := neZero_of_model M
  intro h L L' e' he' r D K hK hnf hDm hL hD
  simp only [le_min_iff] at hγle
  obtain ⟨⟨⟨hγs1, hγi1⟩, ⟨hγf1, hγ21⟩⟩, hγt1'⟩ := hγle
  have hH' : ∀ Hx, Hx ≤ max (max Hs Hi) Hf → Hx * (1 + R) ≤ blockLength κ γ := fun Hx hx ↦
    (mul_le_mul_of_nonneg_right hx (by linarith)).trans hH
  obtain ⟨hδ, hrest⟩ := hs' R hR γ hγ hγs1 (hH' Hs (by simp)) M hM hRot nflat hflat m hm
  obtain ⟨hX, hU, hRd, hRv⟩ := hrest e' he' r D K hK hnf hDm hL hD
  obtain ⟨-, hbL, hC2, -⟩ := hm' γ hγ hγ21 M hM hRot L 0 (L - 2) le_rfl
  obtain ⟨-, hbm, -, -⟩ := hm' γ hγ hγ21 M hM hRot m 0 (m - 2) le_rfl
  have hb34 : 3 / 4 ≤ meanFactor M L := by linarith [(abs_le.1 hbL).1]
  have hbL54 : meanFactor M L ≤ 5 / 4 := by linarith [(abs_le.1 hbL).2]
  have hbm34 : 3 / 4 ≤ meanFactor M m := by linarith [(abs_le.1 hbm).1]
  have hhpos : 0 < blockLength κ γ := (hthr γ hγ hγt1').1
  have hγh : γ * blockLength κ γ ≤ 1 := (hthr γ hγ hγt1').2
  have hγ1 : γ ≤ 1 := hγt1'.trans (hγt1.trans (by norm_num))
  have hh1 : 1 ≤ blockLength κ γ := hhpos
  have hjh : (0 : ℤ) ≤ j₀ * h := by positivity
  have hJh : (0 : ℤ) ≤ J * h := by positivity
  have hj₁h : (j₁ : ℤ) * h = j₀ * h + J * h + h := by rw [hj₁]; push_cast; ring
  have hs : ∀ j, D.slot j + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := fun j ↦ ⟨hD j, by omega, by omega⟩
  have ha : D.ambient + 2 ≤ L' := by omega
  have hs0 : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := ⟨ha, by omega, by omega⟩
  have hK0 : 0 ≤ K := by linarith [hK.1]
  -- the independence and the second moment of the fresh factors
  have hI := fun i hi ↦ (hi' R hR γ hγ hγi1 (hH' Hi (by simp)) M hM hRot nflat hflat m hm i hi).1
  have hT : ∀ i ∈ pairIndex d nflat L' L m, ∫⁻ ω, ENNReal.ofReal
      (matrixOperatorNorm (1 + bkobjT M m L (latticePt nflat i.1) ω) ^ 2) ∂M.P.toMeasure ≤
      ENNReal.ofReal (3 + |Cf|) := fun i hi ↦ by
    refine pgstep_opSq_le M hCf ((hf' R hR γ hγ hγf1 (hH' Hf (by simp)) M hM hRot nflat hflat m hm
      i hi).2.1.trans (ENNReal.ofReal_le_ofReal ?_))
    have h0 : 0 ≤ γ * blockLength κ γ := by positivity
    calc Cf * (γ * blockLength κ γ) ^ 2 ≤ |Cf| * (γ * blockLength κ γ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |Cf| * 1 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      _ = |Cf| := mul_one _
  have hW := pgstep_size_W hd hcstar M hM hRot D hK hnf hs ha hI hT e' he' hb34
  have hbinv : (meanFactor M L)⁻¹ ^ 2 ≤ 16 / 9 := by
    have hb0 : 0 < meanFactor M L := by linarith
    have : (meanFactor M L)⁻¹ ≤ 4 / 3 := by rw [inv_le_comm₀ hb0 (by norm_num)]; linarith
    nlinarith [inv_nonneg.2 hb0.le]
  have hcT : 0 ≤ (3 + |Cf|) * (d : ℝ) ^ 2 := by positivity
  have hCwle : K * ((meanFactor M L)⁻¹ ^ 2 * ((3 + |Cf|) * (d : ℝ) ^ 2)) ≤ Cw * K := by
    rw [hCw, mul_comm K]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hK0
  have hCw0 : 0 ≤ Cw := by positivity
  have hW0 : ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ ∑ j,
      matInner (pgstepW M D m L (meanFactor M L) i x T ω j)
        (pgstepW M D m L (meanFactor M L) i x T ω j)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (Cw * K) * ∑ j, structureFn M e' 2 L (D.slot j) (hL j) :=
    hW.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCwle) le_rfl)
  have hCpos : 0 ≤ 3 * Cs ^ 2 * Cw + 17 * |Cs| := by positivity
  refine ⟨hW0.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl), ?_⟩
  · linarith only [mul_nonneg hCpos hK0]
  -- 𝚫
  have hbL0 : meanFactor M L ≠ 0 := by linarith
  have hq : meanFactor M L / meanFactor M m ≤ 5 / 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hq0 : 0 ≤ meanFactor M L / meanFactor M m := div_nonneg (by linarith) (by linarith)
  have hδ2 : (1 - meanFactor M L / meanFactor M m) ^ 2 ≤ |Cs| ^ 2 * γ :=
    calc _ = |1 - meanFactor M L / meanFactor M m| ^ 2 := (sq_abs _).symm
      _ ≤ (|Cs| * √γ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
          (hδ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))) 2
      _ = |Cs| ^ 2 * γ := by rw [mul_pow, Real.sq_sqrt hγ.le]
  have hq2 : (meanFactor M L / meanFactor M m) ^ 2 ≤ 25 / 9 := by
    nlinarith only [hq, hq0]
  have hKγ : Cs * K * γ ≤ |Cs| * K * γ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hK0) hγ.le
  have hKγ2 : Cs * K * γ ^ 2 ≤ |Cs| * K * γ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hK0) (sq_nonneg _)
  have := pgstep_delta_bound M D hs0 hbL0 hCs hδ2 hq2 hγ.le hγ1 hK0 hCw0 hW0
    (hRv.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hKγ) le_rfl))
    (hRd.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hKγ2) le_rfl))
  simpa only [sq_abs] using this
