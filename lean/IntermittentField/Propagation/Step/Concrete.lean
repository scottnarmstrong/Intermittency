module

public import IntermittentField.Propagation.Step.Sizes
public import IntermittentField.Propagation.Step.OneStep
import IntermittentField.Propagation.Step.Step3
import MatrixChaos.Common.Euler.MomentsQ.Increment
public import IntermittentField.Propagation.Step.Stationary
public import IntermittentField.Frozen.Defs.profile
public import MatrixChaos.Frozen.Defs.chat
import IntermittentField.Block.Factors.Fresh
import IntermittentField.Block.Factors.Indep
import IntermittentField.Block.Factors.Lagged
import IntermittentField.Block.Factors.Mean
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Genealogy.Descent.Pairs
import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.OneBlock
import IntermittentField.Block.Objects.Sig
import IntermittentField.Block.Objects.Measurable
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Frozen.neZero_of_model

/-! # The concrete hypotheses of the one-step estimate

`04:36`–`04:48`, `04:132`. For the index `t = ((i, x), T)` and `N` copies of the shells (`pgcopy`, `Measure.pi`), the
objects `X, U, R^d` (`pgstepTuple`, `pgstepRd`), `T, P, Σ` (`bkobjT`, `bkobjP`, `bkobjSig`) satisfy the hypotheses of
`pgstep_assemble`: `X ⟂ T`, `U ⟂ P` (`pgstep_tuple_indep`, from `bkfac_indep`), and the moment bounds, symmetry and
covariance of Theorem 4.3 (`pgstep_block_facts`). `pgstep_Z_eq`: `Z = W + Δ`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d r : ℕ}

/-- `X ⟂ B` for the tuple of cells of an ambient cell in the cube `z + □_{s-2}`, from the independence of
`B` from the cube matrices of the cells inside (`bkfac_indep`). -/
theorem pgstep_tuple_indep (M : ABKModel d) (D : Design d r) {nflat s : ℤ} {z : Vec d} (b : ℝ)
    {x : Fin d → ℤ} (Tq : (j : Fin r) → cellIndex d (D.slot j) D.ambient) {β : Type*} [MeasurableSpace β]
    {B : (ℤ → ShellField d) → β} (hnf : ∀ j, nflat ≤ D.slot j)
    (hsub : cube (latticePt D.ambient x) D.ambient ⊆ cube z (s - 2)) :
    haveI := neZero_of_model M
    IndepFun B (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
        cube (latticePt c.1 c.2) c.1 ⊆ cube z (s - 2)}) ↦
      cubeMatrix M.nu_pos s z (cube (latticePt c.1.1 c.1.2) c.1.1) ω) M.P.toMeasure →
    IndepFun (pgstepTuple M D s z b x Tq) B M.P.toMeasure := by
  intro hI
  have := neZero_of_model M
  let c : ∀ j, {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧ cube (latticePt c.1 c.2) c.1 ⊆ cube z (s - 2)} :=
    fun j ↦ ⟨(D.slot j, dcScale (D.slot j) D.ambient x + (Tq j : Fin d → ℤ)), hnf j, by
      change cube (latticePt (D.slot j) _) (D.slot j) ⊆ _
      rw [latticePt_add, latticePt_dcScale (D.slot_le j)]
      exact (cube_add_cell_subset _ (D.slot_le j) (Tq j).2).trans hsub⟩
  have hΦ : Measurable fun F : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
      cube (latticePt c.1 c.2) c.1 ⊆ cube z (s - 2)} → Mat d ↦ fun j ↦ b⁻¹ • F (c j) :=
    measurable_pi_iff.2 fun j ↦ (measurable_pi_apply (X := fun _ ↦ Mat d) (c j)).const_smul b⁻¹
  have h := hI.symm.comp hΦ (measurable_id : Measurable (id : β → β))
  convert h using 1
  · funext ω j
    exact pgstepTuple_cell M D s z x b Tq ω j
  · rfl

/-- `𝐙 = 𝐖 + 𝚫` (`04:60`) with `δ = 1 − b_L/b_m`, `𝐖 = 𝐗·(Id + 𝐓)`, `𝚫 = −δ𝐖 + (1−δ)(𝐔·Σ + 𝐑^d)`:
the tuple `𝐙` normalized by `b_m` is `(b_L/b_m)` times the one normalized by `b_L`. -/
theorem pgstep_Z_eq {N : ℕ} (M : ABKModel d) (D : Design d r) (m L L' : ℤ) {bL bm : ℝ} (hb : bL ≠ 0)
    (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ)
    (Tq : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (ω : Fin N → ℤ → ShellField d) :
    pgcopy (pgstepTuple M D m 0 bm x Tq) ω =
      pgstepRight (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) bL x Tq) ω)
          (fun ι ↦ 1 + pgcopy (bkobjT M m L (latticePt D.ambient i.1)) ω ι) +
        ((-(1 - bL / bm)) • pgstepRight (pgcopy (pgstepTuple M D L (latticePt D.ambient i.1) bL x Tq) ω)
          (fun ι ↦ 1 + pgcopy (bkobjT M m L (latticePt D.ambient i.1)) ω ι) +
        (1 - (1 - bL / bm)) • (pgstepRight (pgcopy (pgstepTuple M D L' (latticePt D.ambient i.2) bL x Tq) ω)
            (pgcopy (bkobjSig M m L L' (latticePt D.ambient i.1, latticePt D.ambient i.2)) ω) +
          pgcopy (pgstepRd M D m L L' bL i x Tq) ω)) := by
  funext ι j
  have hZ : pgstepTuple M D m 0 bm x Tq (ω ι) j = (bL / bm) • pgstepTuple M D m 0 bL x Tq (ω ι) j := by
    simp only [pgstepTuple, smul_smul]
    congr 1
    field_simp
  simp only [pgcopy, pgstepRight, pgstepRd, pgstepUSig, Pi.add_apply, Pi.smul_apply, hZ]
  module

theorem pgstep_frob_pow_le_op (A : Mat d) (k : ℕ) :
    MatrixChaos.frobNorm A ^ k ≤ (Real.sqrt d) ^ k * matrixOperatorNorm A ^ k := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (MatrixChaos.frobNorm_nonneg _) (pgstep_frob_le_op A) k

/-- Integrability and the bound of `∫ F` from the bound of `∫⁻ F`. -/
theorem pgstep_integral_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ}
    (hF : AEMeasurable F μ) (h0 : ∀ x, 0 ≤ F x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≤ ENNReal.ofReal C) : Integrable F μ ∧ ∫ ω, F ω ∂μ ≤ C := by
  have hi : Integrable F μ := (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable
    (ae_of_all _ h0)).1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
  exact h

/-- `∫ |A|_F^k ≤ d^{k/2} C` from `∫⁻ |A|_op^k ≤ C`, `k` even. -/
theorem pgstep_frob_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Mat d}
    (hA : AEMeasurable (fun ω ↦ MatrixChaos.frobNorm (A ω)) μ) {k : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (A ω) ^ k) ∂μ ≤ ENNReal.ofReal C) :
    Integrable (fun ω ↦ MatrixChaos.frobNorm (A ω) ^ k) μ ∧
      ∫ ω, MatrixChaos.frobNorm (A ω) ^ k ∂μ ≤ Real.sqrt d ^ k * C := by
  have hd0 : 0 ≤ Real.sqrt d ^ k := by positivity
  refine pgstep_integral_of_lintegral (hA.pow_const k) (fun _ ↦ pow_nonneg (MatrixChaos.frobNorm_nonneg _) k) (by positivity) ?_
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.sqrt d ^ k) * ENNReal.ofReal (matrixOperatorNorm (A ω) ^ k) ∂μ :=
        lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_mul hd0]
          exact ENNReal.ofReal_le_ofReal (pgstep_frob_pow_le_op _ _)
    _ = ENNReal.ofReal (Real.sqrt d ^ k) * ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (A ω) ^ k) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.sqrt d ^ k) * ENNReal.ofReal C := by gcongr
    _ = _ := (ENNReal.ofReal_mul hd0).symm

theorem pgstep_measurable_frobNorm : Measurable (MatrixChaos.frobNorm (d := d)) := by
  simpa only [Real.rpow_one] using (MatrixChaos.continuous_frobNorm_rpow (q := 1) zero_le_one).measurable


theorem pgstep_entry_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Mat d}
    (hP : Integrable P μ) (a b : Fin d) :
    Integrable (fun ω ↦ P ω a b) μ ∧ ∫ ω, P ω a b ∂μ = (∫ ω, P ω ∂μ) a b := by
  have h1 : ∀ a, Integrable (fun ω ↦ P ω a) μ := fun a ↦ hP.eval a
  have h2 := fun b ↦ (h1 a).eval b
  refine ⟨h2 b, ?_⟩
  have e1 := eval_integral (fun a ↦ hP.eval a) a
  have e2 := eval_integral (fun b ↦ h2 b) b
  exact e2.symm.trans (congrArg (fun v ↦ v b) e1.symm)


/-- `X, U, R^d` of the index `(i, x, T)` are a.e. measurable in the shells. -/
theorem pgstep_aemeasurable_objects (M : ABKModel d) (D : Design d r) {L' L m : ℤ}
    (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (iy : Σ i : pairIndex d D.ambient L' L m, pairCells d D.ambient L' i.1)
    (Tq : (j : Fin r) → cellIndex d (D.slot j) D.ambient) (b : ℝ) :
    AEMeasurable (pgstepTuple M D L (latticePt D.ambient iy.1.1.1) b iy.2.1 Tq) M.P.toMeasure ∧
    AEMeasurable (pgstepTuple M D L' (latticePt D.ambient iy.1.1.2) b iy.2.1 Tq) M.P.toMeasure ∧
    AEMeasurable (pgstepRd M D m L L' b iy.1.1 iy.2.1 Tq) M.P.toMeasure := by
  obtain ⟨s1, s2, s3⟩ := pgstep_pair_cell_sub hs iy.1 iy.2
  have hX := pgstep_aemeasurable_tuple M D b s1 Tq
  have hU := pgstep_aemeasurable_tuple M D b s2 Tq
  refine ⟨hX, hU, aemeasurable_pi_iff.2 fun j ↦ ?_⟩
  have hZ := (measurable_pi_apply j).comp_aemeasurable (pgstep_aemeasurable_tuple M D b s3 Tq)
  have hT := (gndesc_aemeasurable_add_sub (μ := M.P.toMeasure) (U := fun _ ↦ (1 : Mat d))
    aemeasurable_const (bkobj_measurable_T M m L (latticePt D.ambient iy.1.1.1)).aemeasurable).1
  have hS : AEMeasurable (bkobjSig M m L L' (latticePt D.ambient iy.1.1.1,
      latticePt D.ambient iy.1.1.2)) M.P.toMeasure :=
    (bkobj_measurable_Sig M m L L' (latticePt D.ambient iy.1.1.1,
      latticePt D.ambient iy.1.1.2)).aemeasurable
  exact (gndesc_aemeasurable_add_sub ((gndesc_aemeasurable_add_sub hZ
    (gndesc_aemeasurable_mul ((measurable_pi_apply j).comp_aemeasurable hX) hT)).2)
    (gndesc_aemeasurable_mul ((measurable_pi_apply j).comp_aemeasurable hU) hS)).2


/-- **The block facts for the index `(i, x, T)` and `N` copies** (`04:36`–`04:48`, Theorem 4.3(1)–(5)):
`X ⟂ T`, `U ⟂ P`, the moments, symmetry and covariance of `T`, `E P = 1`, and `|E Σ|`, with one set of
thresholds for `bkfac_indep`, `bkfac_fresh`, `bkfac_lagged`, `bkfac_mean`. -/
theorem pgstep_block_facts (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
      ∀ (r : ℕ) (D : Design d r), (∀ j, nflat ≤ D.slot j) → nflat ≤ D.ambient →
      D.ambient + 2 + j₁ * h ≤ m →
      ∀ (N : ℕ) (iy : Σ i : pairIndex d D.ambient L' L m, pairCells d D.ambient L' i.1)
        (Tq : (j : Fin r) → cellIndex d (D.slot j) D.ambient),
      let μ := Measure.pi fun _ : Fin N ↦ M.P.toMeasure
      let Tt := pgcopy (N := N) (bkobjT M m L (latticePt D.ambient iy.1.1.1))
      let Pt := pgcopy (N := N) (bkobjP M m L L' (latticePt D.ambient iy.1.1.1, latticePt D.ambient iy.1.1.2))
      let Xt := pgcopy (N := N) (pgstepTuple M D L (latticePt D.ambient iy.1.1.1) (meanFactor M L) iy.2.1 Tq)
      let Ut := pgcopy (N := N) (pgstepTuple M D L' (latticePt D.ambient iy.1.1.2) (meanFactor M L) iy.2.1 Tq)
      AEMeasurable Xt μ ∧ AEMeasurable Ut μ ∧
        AEMeasurable (pgcopy (N := N) (pgstepRd M D m L L' (meanFactor M L) iy.1.1 iy.2.1 Tq)) μ ∧
        Measurable Tt ∧ Measurable Pt ∧ IndepFun Xt Tt μ ∧ iIndepFun (fun ι ω ↦ Tt ω ι) μ ∧
        (∀ ι, IdentDistrib (fun ω ↦ -Tt ω ι) (fun ω ↦ Tt ω ι) μ μ) ∧
        (∀ ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (Tt ω ι) ^ 4) μ) ∧
        (∀ ι, ∫ ω, MatrixChaos.frobNorm (Tt ω ι) ^ 4 ∂μ ≤ Real.sqrt d ^ 4 * (C * (γ * h) ^ 2)) ∧
        (∀ ι a b c e, |MatrixChaos.covTensor μ (fun ω ↦ Tt ω ι) a b c e -
          Real.log (profile M.nu γ cstar m / profile M.nu γ cstar L) * MatrixChaos.chat d a b c e| ≤ C * γ) ∧
        IndepFun Ut Pt μ ∧
        (∀ ι a b, Integrable (fun ω ↦ Pt ω ι a b) μ ∧ ∫ ω, Pt ω ι a b ∂μ = (1 : Mat d) a b) ∧
        (∀ ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (Pt ω ι - 1) ^ 2) μ) ∧
        (∀ ι, ∫ ω, MatrixChaos.frobNorm (Pt ω ι - 1) ^ 2 ∂μ ≤ Real.sqrt d ^ 2 * (C * γ * h)) ∧
        Integrable (bkobjSig M m L L' (latticePt D.ambient iy.1.1.1, latticePt D.ambient iy.1.1.2))
          M.P.toMeasure ∧
        MatrixChaos.frobNorm (∫ ω, bkobjSig M m L L' (latticePt D.ambient iy.1.1.1,
          latticePt D.ambient iy.1.1.2) ω ∂M.P.toMeasure) ≤ Real.sqrt d * (C * γ * h ^ 4) := by
  obtain ⟨H1, hH1, J1, hI⟩ := bkfac_indep d hd cstar hcstar κ hκ
  obtain ⟨H2, hH2, J2, hL⟩ := bkfac_lagged d hd cstar hcstar κ hκ
  obtain ⟨H3, hH3, J3, hF⟩ := bkfac_fresh d hd cstar hcstar κ hκ
  obtain ⟨H4, hH4, J4, hMn⟩ := bkfac_mean d hd cstar hcstar κ hκ
  refine ⟨max (max H1 H2) (max H3 H4), le_max_of_le_left (le_max_of_le_left hH1),
    max (max J1 J2) (max J3 J4), fun J j₀ j₁ hJ h1 h2 h3 ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, hI'⟩ := hI J j₀ j₁ (by omega) h1 h2 h3
  obtain ⟨C₂, γ₂, hγ₂, hL'⟩ := hL J j₀ j₁ (by omega) h1 h2 h3
  obtain ⟨C₃, γ₃, hγ₃, hF'⟩ := hF J j₀ j₁ (by omega) h1 h2 h3
  obtain ⟨C₄, γ₄, hγ₄, hM'⟩ := hMn J j₀ j₁ (by omega) h1 h2 h3
  refine ⟨|C₂| + |C₃| + |C₄|, min (min γ₁ γ₂) (min γ₃ γ₄),
    lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄), fun R hR γ hγ hγle hH M hM hrot nflat hflat m hm ↦ ?_⟩
  have g := le_min_iff.1 hγle
  have g12 := le_min_iff.1 g.1
  have g34 := le_min_iff.1 g.2
  have hHk : ∀ H, H ≤ max (max H1 H2) (max H3 H4) → H * (1 + R) ≤ blockLength κ γ := fun H hH' ↦
    (mul_le_mul_of_nonneg_right hH' (by linarith)).trans hH
  have hIM := hI' R hR γ hγ g12.1 (hHk _ (by simp)) M hM hrot nflat hflat m hm
  have hLM := hL' R hR γ hγ g12.2 (hHk _ (by simp)) M hM hrot nflat hflat m hm
  have hFM := hF' R hR γ hγ g34.1 (hHk _ (by simp)) M hM hrot nflat hflat m hm
  have hMM := hM' R hR γ hγ g34.2 (hHk _ (by simp)) M hM hrot nflat hflat m hm
  have hh1 : 1 ≤ blockLength κ γ := by
    have : (1 : ℝ) ≤ max (max H1 H2) (max H3 H4) * (1 + R) := by
      have : 1 ≤ max (max H1 H2) (max H3 H4) := le_max_of_le_left (le_max_of_le_left hH1)
      nlinarith
    exact_mod_cast this.trans hH
  have := neZero_of_model M
  intro h L L' r D hnf hna hamb N iy Tq μ Tt Pt Xt Ut
  have hLd : L = m - h := rfl
  have hL'd : L' = L - j₀ * h := rfl
  have hjh : (0 : ℤ) ≤ j₀ * h := by positivity
  have hJh : (0 : ℤ) ≤ J * h := by positivity
  have hj₁ : (j₁ : ℤ) * h = j₀ * h + J * h + h := by rw [h3]; push_cast; ring
  have ha : D.ambient + 2 ≤ L' := by omega
  have hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := ⟨ha, by omega, by omega⟩
  have hγh : 0 ≤ γ * h := mul_nonneg hγ.le (by exact_mod_cast (by omega : (0 : ℤ) ≤ h))
  have hC0 : 0 ≤ |C₂| + |C₃| + |C₄| := by positivity
  let i₀ := dcPairEquiv hna ha (by omega : L' ≤ L) iy.1
  have e1 : latticePt nflat i₀.1.1 = latticePt D.ambient iy.1.1.1 := latticePt_dcScale hna _
  have e2 : latticePt nflat i₀.1.2 = latticePt D.ambient iy.1.1.2 := latticePt_dcScale hna _
  obtain ⟨hT0, hP0⟩ := hIM i₀.1 i₀.2
  rw [e1] at hT0
  rw [e1, e2] at hP0
  obtain ⟨hsy, hm4, hcov⟩ := hFM i₀.1 i₀.2
  obtain ⟨hPi, hP1, hm2⟩ := hLM i₀.1 i₀.2
  obtain ⟨hSi, hSn⟩ := hMM.1 i₀.1 i₀.2
  rw [e1] at hsy hm4 hcov
  rw [e1, e2] at hPi hP1 hm2 hSi hSn
  have hTm := bkobj_measurable_T M m L (latticePt D.ambient iy.1.1.1)
  have hPm := bkobj_measurable_P M m L L' (latticePt D.ambient iy.1.1.1, latticePt D.ambient iy.1.1.2)
  have hfn := pgstep_measurable_frobNorm (d := d)
  obtain ⟨hX1, hU1, hR1⟩ := pgstep_aemeasurable_objects M D hs iy Tq (meanFactor M L)
  have hsubL : cube (latticePt D.ambient (iy.2 : Fin d → ℤ)) D.ambient ⊆
      cube (latticePt D.ambient iy.1.1.1) (L - 2) :=
    gndesc_cube_subset_cell (by omega) (gndesc_pair_sub_mem hs iy.1 iy.2)
  have hsubL' : cube (latticePt D.ambient (iy.2 : Fin d → ℤ)) D.ambient ⊆
      cube (latticePt D.ambient iy.1.1.2) (L' - 2) :=
    gndesc_cube_subset_cell (by omega) (show (iy.2 : Fin d → ℤ) - iy.1.1.2 ∈ cellIndex d D.ambient (L' - 2) from
      iy.2.2)
  have hent : ∀ a b : Fin d, Measurable fun x : ℤ → ShellField d ↦ bkobjT M m L
      (latticePt D.ambient iy.1.1.1) x a b := fun a b ↦
    (show Measurable (fun m : Mat d ↦ m a b) from
      (measurable_pi_apply b).comp (measurable_pi_apply a)).comp hTm
  have hmom : ∀ {k : ℕ} {A : (ℤ → ShellField d) → Mat d} {c : ℝ} (hA : Measurable A) (hc : 0 ≤ c),
      ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (A ω) ^ k) ∂M.P.toMeasure ≤ ENNReal.ofReal c →
      ∀ ι : Fin N, Integrable (fun ω : Fin N → ℤ → ShellField d ↦ MatrixChaos.frobNorm (A (ω ι)) ^ k) μ ∧
        ∫ ω, MatrixChaos.frobNorm (A (ω ι)) ^ k ∂μ ≤ Real.sqrt d ^ k * c := fun {k A c} hA hc hl ι ↦ by
    obtain ⟨hi, hb⟩ := pgstep_frob_moment (hfn.comp hA).aemeasurable hc hl
    exact ⟨(pgcopy_integrable (hi.aestronglyMeasurable) ι).2 hi, (pgcopy_integral hi.aestronglyMeasurable ι).trans_le hb⟩
  have hm4' := hm4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self C₃, abs_nonneg C₂, abs_nonneg C₄] : C₃ ≤ |C₂| + |C₃| + |C₄|)
    (sq_nonneg (γ * h))))
  have hh0 : (0 : ℝ) ≤ h := by exact_mod_cast (by omega : (0 : ℤ) ≤ h)
  have hm2' := hm2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self C₂, abs_nonneg C₃, abs_nonneg C₄] : C₂ ≤ |C₂| + |C₃| + |C₄|) hγ.le) hh0))
  have hPe : ∀ a b : Fin d, Measurable fun x : ℤ → ShellField d ↦ bkobjP M m L L'
      (latticePt D.ambient iy.1.1.1, latticePt D.ambient iy.1.1.2) x a b := fun a b ↦
    (show Measurable (fun m : Mat d ↦ m a b) from
      (measurable_pi_apply b).comp (measurable_pi_apply a)).comp hPm
  refine ⟨pgcopy_aemeasurable hX1, pgcopy_aemeasurable hU1, pgcopy_aemeasurable hR1,
    measurable_pi_iff.2 fun ι ↦ hTm.comp (measurable_pi_apply ι),
    measurable_pi_iff.2 fun ι ↦ hPm.comp (measurable_pi_apply ι),
    pgcopy_indep hX1 hTm.aemeasurable (pgstep_tuple_indep M D (meanFactor M L) Tq hnf hsubL hT0),
    pgcopy_iIndep hTm.aemeasurable, fun ι ↦ pgcopy_identDistrib hsy ι,
    fun ι ↦ (hmom (k := 4) hTm (by positivity) hm4' ι).1,
    fun ι ↦ (hmom (k := 4) hTm (by positivity) hm4' ι).2, fun ι a b c e ↦ ?_,
    pgcopy_indep hU1 hPm.aemeasurable (pgstep_tuple_indep M D (meanFactor M L) Tq hnf hsubL' hP0),
    fun ι a b ↦ ?_, fun ι ↦ (hmom (k := 2) (hPm.sub measurable_const) (by positivity) hm2' ι).1,
    fun ι ↦ (hmom (k := 2) (hPm.sub measurable_const) (by positivity) hm2' ι).2, hSi, ?_⟩
  · show |MatrixChaos.covTensor (Measure.pi fun _ : Fin N ↦ M.P.toMeasure)
      (fun ω ↦ bkobjT M m L (latticePt D.ambient iy.1.1.1) (ω ι)) a b c e - _| ≤ _
    rw [pgcopy_covTensor (fun a b ↦ (hent a b).aemeasurable) ι]
    exact (hcov a b c e).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self C₃, abs_nonneg C₂, abs_nonneg C₄] : C₃ ≤ |C₂| + |C₃| + |C₄|) hγ.le)
  · obtain ⟨hia, hib⟩ := pgstep_entry_integral hPi a b
    exact ⟨(pgcopy_integrable (hPe a b).aestronglyMeasurable ι).2 hia,
      (pgcopy_integral (hPe a b).aestronglyMeasurable ι).trans (hib.trans (by rw [hP1]))⟩
  · refine (pgstep_frob_le_op _).trans (mul_le_mul_of_nonneg_left (hSn.trans ?_) (Real.sqrt_nonneg _))
    have : 0 ≤ γ * (h : ℝ) ^ 4 := mul_nonneg hγ.le (pow_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ h)) 4)
    nlinarith [le_abs_self C₄, abs_nonneg C₂, abs_nonneg C₃]


/-- The decoupling term of the copy `ι` on `N = 2` copies as an integral over `P × P`, with the other copy `z.2`
(`04:123`): the integrand of `pgstep_decoupling` with `Wo ω' = (Wc ω', Wc ω')`, `Df Y H = Df(Y)[H]`; for
`ι = 1` the two copies are exchanged (`Measure.prod_swap`). -/
theorem pgstep_dec_term {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (Df : (Fin 2 → Fin r → Mat d) → (Fin 2 → Fin r → Mat d) → ℝ) (Wc H : Ω₀ → Fin r → Mat d)
    (ι : Fin 2) :
    ∫ ω : Fin 2 → Ω₀, Df (fun κ ↦ Wc (ω κ)) (Pi.single ι (H (ω ι))) ∂(Measure.pi fun _ ↦ P) =
      ∫ z : Ω₀ × Ω₀, Df (Function.update (fun _ ↦ Wc z.2) ι (Wc z.1)) (Pi.single ι (H z.1))
        ∂(P.prod P) := by
  fin_cases ι
  · rw [pgstep_pi_two_integral]
    congr 1
    funext z
    congr 2
    funext κ
    fin_cases κ <;> simp
  · rw [pgstep_pi_two_integral_swap]
    congr 1
    funext z
    congr 2
    funext κ
    fin_cases κ <;> simp


/-- The increment `U·E` is the sum over the copies of the increments supported on one copy. -/
theorem pgstepRight_eq_sum {N : ℕ} (X : Fin N → Fin r → Mat d) (T : Fin N → Mat d) :
    pgstepRight X T = ∑ ι, Pi.single ι (fun j ↦ X ι j * T ι) := by
  funext i j
  simp only [Finset.sum_apply, Pi.single_apply, pgstepRight, ite_apply, Pi.zero_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end IntermittentField
