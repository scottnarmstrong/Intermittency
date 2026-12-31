module

public import IntermittentField.Propagation.Step.Concrete
public import IntermittentField.Propagation.Step.Step3
public import IntermittentField.Block.Decoupling.Main
import IntermittentField.Propagation.Step.Taylor
import MatrixChaos.Common.Euler.MomentsQ.Increment
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Block.Objects.Sig
import IntermittentField.Propagation.Semigroup.Regularity
import IntermittentField.Propagation.Step.Stationary
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.OneBlock

/-! # Step 3a: the decoupling hypothesis `hdec` of `pgstep_assemble`

`04:122`–`04:127`.

**Step 3a of the one-step estimate: the application of the decoupling lemma.** `04:122`–`04:127`. For `f ∈ C⁴` with
`‖f‖* < ∞` and a copy `ι`, the test maps `Θ(V, A) = ∇_ι f(W, V·A)` (`pgstepTheta`: the other copies fixed at `W`, a
measurable function of the random element `ω'` of `bkdec_decoupling`) are bounded by `‖f‖*` and `‖f‖*`-Lipschitz in
`A`
(`pgstepTheta_le`, `pgstepTheta_lip`, `pgstepTheta_measurable`). `pgstep_decoupling` applies
`bkdec_decoupling` to them and identifies its `F` with the paper's term, through `pgstepGrad_pairing`:
`∑_j ⟨∇_ι f(Y), U_j(Σ − EΣ)⟩ = Df(Y)[(U(Σ − EΣ)) in copy ι]`, with `Y` the tuple whose copy `ι` is `U·P`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

section
open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

/-- **Step 3a** (`04:122`–`04:127`): the decoupling bound for the test maps `∇_ι f`, with `A_Θ = L_Θ = ‖f‖*`. -/
theorem pgstep_decoupling (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
      ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.HasMarginalConstant K →
      (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * h ≤ m →
      ∀ hD : ∀ j, D.slot j + 2 ≤ L',
      ∀ {N : ℕ} (f : (Fin N → Fin r → Mat d) → ℝ), ContDiff ℝ 4 f → pgsemiNorm f ≠ ⊤ →
      ∀ ι : Fin N, ∀ (Ω' : Type) [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
        (Wo : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
          ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω' → Fin N → Fin r → Mat d),
        (∀ i x Tq, Measurable (Wo i x Tq)) →
        let Ui := fun (i : (Fin d → ℤ) × (Fin d → ℤ)) x Tq ↦
          pgstepTuple M D L' (latticePt D.ambient i.2) (meanFactor M L) x Tq
        let F : (ℤ → ShellField d) × Ω' → ℝ := fun z ↦
          pairCellAvg (n := D.ambient) (L' := L') (L := L) (m := m) fun i x ↦
            ∑' Tq, (D.law Tq).toReal * fderiv ℝ f
              (Function.update (Wo i.1 x.1 Tq z.2) ι (fun j ↦ Ui i.1 x.1 Tq z.1 j *
                bkobjP M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) z.1))
              (Pi.single ι (fun j ↦ Ui i.1 x.1 Tq z.1 j *
                (bkobjSig M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) z.1 -
                  ∫ ω', bkobjSig M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω'
                    ∂M.P.toMeasure)))
        Integrable F (M.P.toMeasure.prod μ') ∧
          ENNReal.ofReal |∫ z, F z ∂(M.P.toMeasure.prod μ')| ≤
            ENNReal.ofReal (C * K * γ * (2 * (pgsemiNorm f).toReal)) *
              ∑ j, structureFn M e' 2 L' (D.slot j) (hD j) := by
  obtain ⟨Hs, hHs, J₁, hdec⟩ := bkdec_decoupling d hd cstar hcstar κ hκ
  refine ⟨Hs, hHs, J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, γ₀, hγ₀, H⟩ := hdec J j₀ j₁ hJ hJ1 hj₀ hj₁
  refine ⟨C, γ₀, hγ₀, fun R hR γ hγ hγle hHR M hM hrot nflat hflat m hm ↦ ?_⟩
  have := neZero_of_model M
  intro h L L' e' he' r D K hK hnf hamb hD N f hf hfn ι Ω' _ μ' _ Wo hWo Ui F
  have hB0 : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
  obtain ⟨hI, hB⟩ := H R hR γ hγ hγle hHR M hM hrot nflat hflat m hm e' he' r D K hK hnf hamb hD Ω' μ'
    (fun i x Tq ω' p ↦ pgstepTheta f ι (Wo i x Tq ω') p) (pgsemiNorm f).toReal (pgsemiNorm f).toReal
    hB0 hB0 (fun i x Tq ↦ pgstepTheta_measurable hf ι (hWo i x Tq))
    (fun i x Tq ω' p ↦ pgstepTheta_le hfn ι _ p)
    (fun i x Tq ω' U A A' ↦ pgstepTheta_lip hf hfn ι _ U A A')
  have hFeq : F = fun z ↦ pairCellAvg (n := D.ambient) (L' := L') (L := L) (m := m) fun i x ↦
      ∑' Tq, (D.law Tq).toReal * ∑ j, matInner
        (pgstepTheta f ι (Wo i.1 x.1 Tq z.2) (Ui i.1 x.1 Tq z.1,
          bkobjP M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) z.1) j)
        (Ui i.1 x.1 Tq z.1 j *
          (bkobjSig M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) z.1 -
            ∫ ω', bkobjSig M m L L' (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω'
              ∂M.P.toMeasure)) := by
    funext z
    simp only [F, pgstepTheta, pgstepGrad_pairing]
  rw [hFeq]
  refine ⟨hI, hB.trans (le_of_eq ?_)⟩
  congr 2
  ring

end

variable {d N r : ℕ}

private theorem pgstep_frob_single_le (V : Fin N → Fin r → Mat d) (ι : Fin N) :
    pgsemiFrob (Pi.single ι (V ι) : Fin N → Fin r → Mat d) ≤ pgsemiFrob V := by
  have h0 : MatrixChaos.frobNorm (0 : Mat d) = 0 := by
    simpa using MatrixChaos.frobNorm_smul_eq 0 (0 : Mat d)
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases h : i = ι
  · subst h; simp
  · simp [Pi.single_eq_of_ne h, h0, sq_nonneg]

private theorem pgstep_measurable_single (ι : Fin N) :
    Measurable (fun V : Fin r → Mat d ↦ (Pi.single ι V : Fin N → Fin r → Mat d)) :=
  measurable_pi_iff.2 fun κ ↦ by
    by_cases h : κ = ι
    · subst h; simp only [Pi.single_eq_same]; exact measurable_id
    · simp only [Pi.single_eq_of_ne h]; exact measurable_const

section Abstract

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem pgstep_aem_K {H : Ω₀ → Fin r → Mat d} (hH : AEMeasurable H P) (ι : Fin N) :
    AEMeasurable (fun x ↦ pgsemiFrob (Pi.single ι (H x) : Fin N → Fin r → Mat d)) P := by
  exact pgstep_frob_continuous.measurable.comp_aemeasurable ((pgstep_measurable_single ι).comp_aemeasurable hH)

/-- `|H x|` is integrable on one copy when it is dominated on `N` copies by an integrable function. -/
private theorem pgstep_single_integrable {H : Ω₀ → Fin r → Mat d} (hH : AEMeasurable H P) (ι : Fin N)
    {g : (Fin N → Ω₀) → ℝ} (hg : Integrable g (Measure.pi fun _ : Fin N ↦ P))
    (hle : ∀ ω : Fin N → Ω₀, pgsemiFrob (Pi.single ι (H (ω ι)) : Fin N → Fin r → Mat d) ≤ g ω) :
    Integrable (fun x ↦ pgsemiFrob (Pi.single ι (H x) : Fin N → Fin r → Mat d)) P := by
  have hKm := pgstep_aem_K hH ι
  refine (pgcopy_integrable hKm.aestronglyMeasurable ι).1 (hg.mono'
    (hKm.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ ι)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_))
  rw [Real.norm_of_nonneg (pgsemi_frob_nonneg _)]
  exact hle ω

/-- The integrands of the decoupling term of the copy `ι` on `P × P` and on `Fin N → Ω₀` are integrable
when `|H x|` is. -/
private theorem pgstep_dec_integrable {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f)
    (hfn : pgsemiNorm f ≠ ⊤) {Wc H : Ω₀ → Fin r → Mat d} (hW : AEMeasurable Wc P)
    (hH : AEMeasurable H P) (ι : Fin N)
    (hK : Integrable (fun x ↦ pgsemiFrob (Pi.single ι (H x) : Fin N → Fin r → Mat d)) P) :
    Integrable (fun z : Ω₀ × Ω₀ ↦ fderiv ℝ f (Function.update (fun _ ↦ Wc z.2) ι (Wc z.1))
      (Pi.single ι (H z.1))) (P.prod P) ∧
    Integrable (fun ω : Fin N → Ω₀ ↦ fderiv ℝ f (fun κ ↦ Wc (ω κ)) (Pi.single ι (H (ω ι))))
      (Measure.pi fun _ ↦ P) := by
  have hB : ∀ (V Hh : Fin N → Fin r → Mat d), ‖fderiv ℝ f V Hh‖ ≤
      (pgsemiNorm f).toReal * pgsemiFrob Hh := fun V Hh ↦ by
    rw [Real.norm_eq_abs]; exact pgstep_fderiv_le hfn V Hh
  constructor
  · have h1 : Integrable (fun z : Ω₀ × Ω₀ ↦ pgsemiFrob (Pi.single ι (H z.1) : Fin N → Fin r → Mat d))
        (P.prod P) :=
      (measurePreserving_fst (μ := P) (ν := P)).integrable_comp hK.aestronglyMeasurable |>.2 hK
    have hq := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := P))
    have hq2 := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := P))
    refine (h1.const_mul _).mono' (pgstep_aem_fderiv hf ?_ ?_).aestronglyMeasurable
      (ae_of_all _ fun z ↦ hB _ _)
    · refine aemeasurable_pi_iff.2 fun κ ↦ ?_
      simp only [Function.update_apply]
      by_cases h : κ = ι
      · simp only [h, ite_true]; exact hW.comp_quasiMeasurePreserving hq
      · simp only [h, ite_false]; exact hW.comp_quasiMeasurePreserving hq2
    · exact (pgstep_measurable_single ι).comp_aemeasurable (hH.comp_quasiMeasurePreserving hq)
  · have h1 := (pgcopy_integrable (N := N) hK.aestronglyMeasurable ι).2 hK
    have hq := Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦ P) ι
    refine (h1.const_mul _).mono' (pgstep_aem_fderiv hf (pgcopy_aemeasurable hW) ?_).aestronglyMeasurable
      (ae_of_all _ fun z ↦ hB _ _)
    exact (pgstep_measurable_single ι).comp_aemeasurable (hH.comp_quasiMeasurePreserving hq)

/-- The decoupling term of the copy `ι` for `N = 1` as an integral over `P × P` (the other variable is unused). -/
private theorem pgstep_dec_term_one
    (Df : (Fin 1 → Fin r → Mat d) → (Fin 1 → Fin r → Mat d) → ℝ) (Wc H : Ω₀ → Fin r → Mat d)
    (ι : Fin 1) :
    ∫ ω : Fin 1 → Ω₀, Df (fun κ ↦ Wc (ω κ)) (Pi.single ι (H (ω ι))) ∂(Measure.pi fun _ ↦ P) =
      ∫ z : Ω₀ × Ω₀, Df (Function.update (fun _ ↦ Wc z.2) ι (Wc z.1)) (Pi.single ι (H z.1))
        ∂(P.prod P) := by
  have hι : ι = default := Subsingleton.elim _ _
  subst hι
  have e : ∀ x : Ω₀, ∀ y : Ω₀, Function.update (fun _ : Fin 1 ↦ Wc y) default (Wc x) = fun _ ↦ Wc x :=
    fun x y ↦ funext fun κ ↦ by rw [Subsingleton.elim κ default]; simp
  simp only [e]
  rw [integral_fun_fst (fun x ↦ Df (fun _ ↦ Wc x) (Pi.single default (H x))), probReal_univ,
    one_smul, ← (measurePreserving_funUnique P (Fin 1)).integral_comp'
      (fun x ↦ Df (fun _ ↦ Wc x) (Pi.single default (H x)))]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have : (fun κ : Fin 1 ↦ Wc (ω κ)) = fun _ ↦ Wc (ω default) :=
    funext fun κ ↦ by rw [Subsingleton.elim κ default]
  simp only [this]
  rfl

private theorem pgstep_dec_term_eq (hN : N = 1 ∨ N = 2)
    (Df : (Fin N → Fin r → Mat d) → (Fin N → Fin r → Mat d) → ℝ) (Wc H : Ω₀ → Fin r → Mat d)
    (ι : Fin N) :
    ∫ ω : Fin N → Ω₀, Df (fun κ ↦ Wc (ω κ)) (Pi.single ι (H (ω ι))) ∂(Measure.pi fun _ ↦ P) =
      ∫ z : Ω₀ × Ω₀, Df (Function.update (fun _ ↦ Wc z.2) ι (Wc z.1)) (Pi.single ι (H z.1))
        ∂(P.prod P) := by
  rcases hN with rfl | rfl
  · exact pgstep_dec_term_one Df Wc H ι
  · exact pgstep_dec_term Df Wc H ι

end Abstract

/-- The weights of the indices of positive weight sum to `1` (the `hc1` of `pgstep_assemble_ae` over
`{t // 0 < c t}`). -/
theorem pgstep_pos_weights_sum (D : Design d r) {L' L m : ℤ}
    (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) :
    ∑ t : {t : PgIdx D L' L m // 0 < pgstepWeight D L' L m t}, pgstepWeight D L' L m t.1 = 1 := by
  simpa [pgstepWeight_sum D hs] using pgstep_sum_pos D L' L m (fun _ ↦ 1)

/-- **Step 3a for the average** (`04:122`–`04:127`): the term `⟨⟨Df(Y)[U(Σ − EΣ)]⟩⟩ = ∑_t c_t E Df(Y_t)[U_t(Σ_t − EΣ_t)]`
of `pgstep_assemble`, over the indices of positive weight, is at most `N` times the decoupling bound
(`N ∈ {1, 2}` copies; `U, P, Σ` of the index `t = (i, x, T)` on the `N` copies). -/
theorem pgstep_dec (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
      ∀ e' : Vec d, vecNorm e' = 1 →
      ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.HasMarginalConstant K →
      (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * h ≤ m →
      ∀ hD : ∀ j, D.slot j + 2 ≤ L',
      ∀ {N : ℕ}, (N = 1 ∨ N = 2) → ∀ f : (Fin N → Fin r → Mat d) → ℝ, ContDiff ℝ 4 f →
      pgsemiNorm f ≠ ⊤ →
      let μ := Measure.pi fun _ : Fin N ↦ M.P.toMeasure
      let U := fun t : PgIdx D L' L m ↦ pgcopy (N := N)
        (pgstepTuple M D L' (latticePt D.ambient t.1.1.1.2) (meanFactor M L) t.1.2.1 t.2)
      let P := fun t : PgIdx D L' L m ↦ pgcopy (N := N)
        (bkobjP M m L L' (latticePt D.ambient t.1.1.1.1, latticePt D.ambient t.1.1.1.2))
      let S := fun t : PgIdx D L' L m ↦ pgcopy (N := N)
        (bkobjSig M m L L' (latticePt D.ambient t.1.1.1.1, latticePt D.ambient t.1.1.1.2))
      (∀ t, 0 < pgstepWeight D L' L m t → Integrable (fun ω ↦ pgsemiFrob (U t ω)) μ) →
      (∀ t, 0 < pgstepWeight D L' L m t →
        Integrable (fun ω ↦ pgsemiFrob (pgstepRight (U t ω) (S t ω))) μ) →
      ENNReal.ofReal |∑ t : {t : PgIdx D L' L m // 0 < pgstepWeight D L' L m t},
          pgstepWeight D L' L m t.1 * ∫ ω, fderiv ℝ f (pgstepRight (U t.1 ω) (P t.1 ω))
            (pgstepRight (U t.1 ω) (fun i ↦ S t.1 ω i - ∫ ω', bkobjSig M m L L'
              (latticePt D.ambient t.1.1.1.1.1, latticePt D.ambient t.1.1.1.1.2) ω' ∂M.P.toMeasure)) ∂μ| ≤
        N * (ENNReal.ofReal (C * K * γ * (2 * (pgsemiNorm f).toReal)) *
          ∑ j, structureFn M e' 2 L' (D.slot j) (hD j)) := by
  obtain ⟨Hs, hHs, J₁, hdec⟩ := pgstep_decoupling d hd cstar hcstar κ hκ
  refine ⟨Hs, hHs, J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, γ₀, hγ₀, H⟩ := hdec J j₀ j₁ hJ hJ1 hj₀ hj₁
  refine ⟨C, γ₀, hγ₀, fun R hR γ hγ hγle hHR M hM hrot nflat hflat m hm ↦ ?_⟩
  have := neZero_of_model M
  intro h L L' e' he' r D K hK hnf hamb hD N hN f hf hfn μ U P S hU1 hH1
  classical
  have hLd : L = m - h := rfl
  have hL'd : L' = L - j₀ * h := rfl
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ Hs * (1 + R) := by nlinarith
    exact_mod_cast this.trans hHR
  have hj : (j₁ : ℤ) * h = j₀ * h + J * h + h := by rw [hj₁]; push_cast; ring
  have hJh : (0 : ℤ) ≤ J * h := by positivity
  have hjh : (0 : ℤ) ≤ j₀ * h := by positivity
  have hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := ⟨by omega, by omega, by omega⟩
  -- the single-copy objects of the index `(i, x, T)`
  let U1 := fun (i : (Fin d → ℤ) × (Fin d → ℤ)) (x : Fin d → ℤ)
    (Tq : (j : Fin r) → cellIndex d (D.slot j) D.ambient) ↦
    pgstepTuple M D L' (latticePt D.ambient i.2) (meanFactor M L) x Tq
  let P1 := fun (i : (Fin d → ℤ) × (Fin d → ℤ)) ↦
    bkobjP M m L L' (latticePt D.ambient i.1, latticePt D.ambient i.2)
  let S1 := fun (i : (Fin d → ℤ) × (Fin d → ℤ)) ↦
    bkobjSig M m L L' (latticePt D.ambient i.1, latticePt D.ambient i.2)
  let a := fun i ↦ ∫ ω', S1 i ω' ∂M.P.toMeasure
  let Wc := fun i x Tq (ω : ℤ → ShellField d) (j : Fin r) ↦ U1 i x Tq ω j * P1 i ω
  let H1 := fun i x Tq (ω : ℤ → ShellField d) (j : Fin r) ↦ U1 i x Tq ω j * (S1 i ω - a i)
  have hU1m : ∀ t : PgIdx D L' L m, AEMeasurable (U1 t.1.1.1 t.1.2.1 t.2) M.P.toMeasure := fun t ↦
    pgstep_aemeasurable_tuple M D (meanFactor M L) (pgstep_pair_cell_sub hs t.1.1 t.1.2).2.1 t.2
  have hP1m : ∀ i, Measurable (P1 i) := fun i ↦ bkobj_measurable_P M m L L' _
  have hS1m : ∀ i, Measurable (S1 i) := fun i ↦ bkobj_measurable_Sig M m L L' _
  have hWcm : ∀ t : PgIdx D L' L m, AEMeasurable (Wc t.1.1.1 t.1.2.1 t.2) M.P.toMeasure := fun t ↦
    aemeasurable_pi_iff.2 fun j ↦ gndesc_aemeasurable_mul ((measurable_pi_apply j).comp_aemeasurable (hU1m t))
      (hP1m _).aemeasurable
  have hHm : ∀ t : PgIdx D L' L m, AEMeasurable (H1 t.1.1.1 t.1.2.1 t.2) M.P.toMeasure := fun t ↦
    aemeasurable_pi_iff.2 fun j ↦ gndesc_aemeasurable_mul ((measurable_pi_apply j).comp_aemeasurable (hU1m t))
      ((gndesc_aemeasurable_add_sub (hS1m _).aemeasurable aemeasurable_const).2)
  -- integrability of the size of the increment of one copy
  have hKi : ∀ t : PgIdx D L' L m, 0 < pgstepWeight D L' L m t → ∀ ι : Fin N, Integrable (fun x ↦
      pgsemiFrob (Pi.single ι (H1 t.1.1.1 t.1.2.1 t.2 x) : Fin N → Fin r → Mat d)) M.P.toMeasure := by
    intro t ht ι
    refine pgstep_single_integrable (hHm t) ι (g := fun ω ↦ pgsemiFrob (pgstepRight (U t ω) (S t ω)) +
      pgsemiFrob (U t ω) * MatrixChaos.frobNorm (a t.1.1.1)) ((hH1 t ht).add ((hU1 t ht).mul_const _))
      fun ω ↦ ?_
    have e : pgstepRight (U t ω) (fun i ↦ S t ω i - a t.1.1.1) =
        pgstepRight (U t ω) (S t ω) + pgstepRight (U t ω) (fun _ ↦ -a t.1.1.1) := by
      funext i j
      simp only [pgstepRight, Pi.add_apply, sub_eq_add_neg, mul_add, mul_neg]
    have hn : MatrixChaos.frobNorm (-a t.1.1.1) ≤ MatrixChaos.frobNorm (a t.1.1.1) := by
      rw [← neg_one_smul ℝ (a t.1.1.1), MatrixChaos.frobNorm_smul_eq]; simp
    exact (pgstep_frob_single_le (pgstepRight (U t ω) (fun i ↦ S t ω i - a t.1.1.1)) ι).trans
      (e ▸ (pgstep_frob_add_le _ _).trans (add_le_add_right (pgsemi_frob_mul_right_le _ _
        (MatrixChaos.frobNorm_nonneg _) fun _ ↦ hn) _))
  let Wm := fun i x Tq ↦ if hw : AEMeasurable (Wc i x Tq) M.P.toMeasure then hw.mk _ else fun _ ↦ 0
  have hWm : ∀ i x Tq, Measurable (Wm i x Tq) := fun i x Tq ↦ by
    by_cases hw : AEMeasurable (Wc i x Tq) M.P.toMeasure
    · simp only [Wm, hw, ↓reduceDIte]; exact hw.measurable_mk
    · simp only [Wm, hw, ↓reduceDIte]; exact measurable_const
  have hWae : ∀ t : PgIdx D L' L m, ∀ᵐ x ∂M.P.toMeasure,
      Wc t.1.1.1 t.1.2.1 t.2 x = Wm t.1.1.1 t.1.2.1 t.2 x := fun t ↦ by
    simp only [Wm, hWcm t, ↓reduceDIte]; exact (hWcm t).ae_eq_mk
  let gm := fun (ι : Fin N) i x Tq (z : (ℤ → ShellField d) × (ℤ → ShellField d)) ↦
    fderiv ℝ f (Function.update (fun _ ↦ Wm i x Tq z.2) ι (Wc i x Tq z.1)) (Pi.single ι (H1 i x Tq z.1))
  let gc := fun (ι : Fin N) i x Tq (z : (ℤ → ShellField d) × (ℤ → ShellField d)) ↦
    fderiv ℝ f (Function.update (fun _ ↦ Wc i x Tq z.2) ι (Wc i x Tq z.1)) (Pi.single ι (H1 i x Tq z.1))
  let Gp := fun (ι : Fin N) i x Tq (ω : Fin N → ℤ → ShellField d) ↦
    fderiv ℝ f (fun κ ↦ Wc i x Tq (ω κ)) (Pi.single ι (H1 i x Tq (ω ι)))
  have hdecι : ∀ ι : Fin N, Integrable (fun z ↦ pgstepAvg D L' L m (fun i x Tq ↦ gm ι i x Tq z))
        (M.P.toMeasure.prod M.P.toMeasure) ∧
      ENNReal.ofReal |∫ z, pgstepAvg D L' L m (fun i x Tq ↦ gm ι i x Tq z)
        ∂(M.P.toMeasure.prod M.P.toMeasure)| ≤
      ENNReal.ofReal (C * K * γ * (2 * (pgsemiNorm f).toReal)) *
        ∑ j, structureFn M e' 2 L' (D.slot j) (hD j) := fun ι ↦ by
    have := H R hR γ hγ hγle hHR M hM hrot nflat hflat m hm e' he' r D K hK hnf hamb hD f hf hfn ι
      (ℤ → ShellField d) M.P.toMeasure (fun i x Tq ω' _ ↦ Wm i x Tq ω') fun i x Tq ↦ measurable_pi_iff.2 fun _ ↦ hWm i x Tq
    simp only [tsum_fintype] at this
    exact this
  have hint : ∀ t : PgIdx D L' L m, 0 < pgstepWeight D L' L m t → ∀ ι : Fin N,
      Integrable (gc ι t.1.1.1 t.1.2.1 t.2) (M.P.toMeasure.prod M.P.toMeasure) ∧
      Integrable (Gp ι t.1.1.1 t.1.2.1 t.2) μ := fun t ht ι ↦
    pgstep_dec_integrable hf hfn (hWcm t) (hHm t) ι (hKi t ht ι)
  have hae : ∀ (t : PgIdx D L' L m) (ι : Fin N), gm ι t.1.1.1 t.1.2.1 t.2 =ᵐ[M.P.toMeasure.prod M.P.toMeasure]
      gc ι t.1.1.1 t.1.2.1 t.2 := fun t ι ↦ by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := M.P.toMeasure)
      (ν := M.P.toMeasure)).ae (hWae t)] with z hz
    simp only [gm, gc, hz]
  have hE1 : ∀ ι : Fin N, ∫ z, pgstepAvg D L' L m (fun i x Tq ↦ gm ι i x Tq z)
      ∂(M.P.toMeasure.prod M.P.toMeasure) =
      ∑ t : PgIdx D L' L m, pgstepWeight D L' L m t * ∫ ω, Gp ι t.1.1.1 t.1.2.1 t.2 ω ∂μ := fun ι ↦ by
    rw [pgstepAvg_integral D L' L m (gm ι) fun t ht ↦ ((hint t ht ι).1).congr (hae t ι).symm,
      pgstepAvg_eq_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    exact (integral_congr_ae (hae t ι)).trans (pgstep_dec_term_eq hN (fun Y Hh ↦ fderiv ℝ f Y Hh)
      (Wc t.1.1.1 t.1.2.1 t.2) (H1 t.1.1.1 t.1.2.1 t.2) ι).symm
  have hlin : ∀ t : PgIdx D L' L m, 0 < pgstepWeight D L' L m t →
      ∫ ω, fderiv ℝ f (pgstepRight (U t ω) (P t ω)) (pgstepRight (U t ω)
        (fun i ↦ S t ω i - a t.1.1.1)) ∂μ = ∑ ι, ∫ ω, Gp ι t.1.1.1 t.1.2.1 t.2 ω ∂μ := fun t ht ↦ by
    rw [← integral_finsetSum _ fun ι _ ↦ (hint t ht ι).2]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have := pgstepRight_eq_sum (U t ω) (fun i ↦ S t ω i - a t.1.1.1)
    beta_reduce
    rw [this, map_sum]
    rfl
  refine le_of_eq_of_le (congrArg (fun y ↦ ENNReal.ofReal |y|) (pgstep_sum_pos D L' L m (fun t ↦
    ∫ ω, fderiv ℝ f (pgstepRight (U t ω) (P t ω)) (pgstepRight (U t ω)
      (fun i ↦ S t ω i - a t.1.1.1)) ∂μ))) ?_
  have hsum : ∑ t, pgstepWeight D L' L m t * ∫ ω, fderiv ℝ f (pgstepRight (U t ω) (P t ω))
      (pgstepRight (U t ω) (fun i ↦ S t ω i - a t.1.1.1)) ∂μ =
      ∑ ι : Fin N, ∫ z, pgstepAvg D L' L m (fun i x Tq ↦ gm ι i x Tq z)
        ∂(M.P.toMeasure.prod M.P.toMeasure) := by
    calc _ = ∑ t, pgstepWeight D L' L m t * ∑ ι, ∫ ω, Gp ι t.1.1.1 t.1.2.1 t.2 ω ∂μ :=
          Finset.sum_congr rfl fun t _ ↦ by
            rcases (pgstepWeight_nonneg D L' L m t).eq_or_lt with h0 | h0
            · simp [← h0]
            · rw [hlin t h0]
      _ = ∑ ι : Fin N, ∑ t, pgstepWeight D L' L m t * ∫ ω, Gp ι t.1.1.1 t.1.2.1 t.2 ω ∂μ := by
          simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun ι _ ↦ (hE1 ι).symm
  rw [hsum]
  calc _ ≤ ENNReal.ofReal (∑ ι : Fin N, |∫ z, pgstepAvg D L' L m (fun i x Tq ↦ gm ι i x Tq z)
          ∂(M.P.toMeasure.prod M.P.toMeasure)|) :=
        ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ ι : Fin N, ENNReal.ofReal |∫ z, pgstepAvg D L' L m (fun i x Tq ↦ gm ι i x Tq z)
          ∂(M.P.toMeasure.prod M.P.toMeasure)| :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    _ ≤ ∑ _ι : Fin N, ENNReal.ofReal (C * K * γ * (2 * (pgsemiNorm f).toReal)) *
          ∑ j, structureFn M e' 2 L' (D.slot j) (hD j) := Finset.sum_le_sum fun ι _ ↦ (hdecι ι).2
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end IntermittentField
