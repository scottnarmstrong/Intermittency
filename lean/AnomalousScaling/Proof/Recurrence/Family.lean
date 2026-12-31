module

public import AnomalousScaling.Model.Block.Means
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.BlockRemainders
import AnomalousScaling.Proof.Recurrence.FreshFamily
import AnomalousScaling.Proof.Recurrence.LinearCombine
import AnomalousScaling.Root.Defs.Expansion

/-!
# The recurrence for arbitrary families of vectors

Towards AZ Lemma 14.12 (`l.inc.recurrence`): the assembly of Proposition 4.1 uses the vectors of the
cells only through the two identities of the block, their locality, the stationarity of their
moments, the estimates of the remainders and the decoupling of the coarse slope from the test of the
grandchildren. So it holds for every family with these properties.

This is not Lemma 14.12 itself: the Lemma derives the decoupling from its Lemma 14.11, while here it
is a hypothesis.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

/-- The three errors of the recurrence add up. -/
private theorem family_combine {W Gn Ln mult U M₀ V p γ Cr Cf Cd Cm : ℝ} (hp : 0 ≤ p) (hγ : 0 ≤ γ)
    (hCr : 0 ≤ Cr) (hCd : 0 ≤ Cd) (hCm : 0 ≤ Cm) (hV : V ≤ 2 * U)
    (hE : |W - Gn - p * Ln| ≤ Cr * p ^ 2 * γ * V) (hF : |Gn - mult * U| ≤ Cf * p ^ 2 * γ * U)
    (hL : |Ln - M₀ * V| ≤ Cd * p * γ * V + Cm * p * γ * V) :
    |W - mult * U - p * M₀ * V| ≤ (Cf + 2 * (Cr + Cd + Cm)) * p ^ 2 * γ * U := by
  have heq : W - mult * U - p * M₀ * V =
      (W - Gn - p * Ln) + (Gn - mult * U) + p * (Ln - M₀ * V) := by ring
  rw [heq]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_of_nonneg hp]
  refine (add_le_add (add_le_add hE hF) (mul_le_mul_of_nonneg_left hL hp)).trans ?_
  have hCoeff : 0 ≤ (Cr + Cd + Cm) * p ^ 2 * γ := by positivity
  calc
    _ = Cf * p ^ 2 * γ * U + (Cr + Cd + Cm) * p ^ 2 * γ * V := by ring
    _ ≤ Cf * p ^ 2 * γ * U + (Cr + Cd + Cm) * p ^ 2 * γ * (2 * U) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hV hCoeff)
    _ = _ := by ring

/-- The remainders of the block are measurable, by the two identities. -/
private theorem family_remainders_aemeasurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T P K : Ω → Mat d} {x c f v w : Ω → Vec d} (hT : AEMeasurable T μ)
    (hP : AEMeasurable P μ) (hK : AEMeasurable K μ) (hx : AEMeasurable x μ)
    (hc : AEMeasurable c μ) (hf : AEMeasurable f μ)
    (hv : ∀ ω, matVecMul (matTranspose (T ω)) (c ω) =
      matVecMul (matTranspose (P ω)) (x ω) + v ω)
    (hw : ∀ ω, f ω = matVecMul (matTranspose (T ω)) (c ω) +
      matVecMul (matTranspose (K ω)) (x ω) + w ω) :
    AEMeasurable v μ ∧ AEMeasurable w μ := by
  have h1 := recurrence_aemeasurable_transposeMul hT hc
  constructor
  · refine (h1.sub (recurrence_aemeasurable_transposeMul hP hx)).congr (ae_of_all _ fun ω ↦ ?_)
    exact sub_eq_iff_eq_add'.2 (hv ω)
  · refine (hf.sub (h1.add (recurrence_aemeasurable_transposeMul hK hx))).congr
      (ae_of_all _ fun ω ↦ ?_)
    exact sub_eq_iff_eq_add'.2 (hw ω)

/-- **The recurrence of a residue block for arbitrary vectors** (AZ Lemma 14.12 with the
conclusion of Lemma 14.11, the decoupling, as a hypothesis). The vectors `x`,
`c` and `f` stand for the grandchildren, the children and the parents, `v` and `w` for the two
remainders, and `S₀`, `S₁`, `S₂` for the moments at the scales `L'`, `L`, `m`. -/
theorem recurrence_of_family (d j : ℕ) {D A B Cf Cd K₀ : ℝ} (hD : 1 ≤ D) (hA : 1 ≤ A)
    (hB : 0 ≤ B) (hCf : 0 ≤ Cf) (hCd : 0 ≤ Cd) (hK₀ : 0 ≤ K₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) {γ p h : ℝ}, 0 < γ → 2 ≤ p → p * Real.sqrt γ ≤ 1 →
      (p + 5) * γ ≤ 1 → p ^ 2 * γ ≤ 1 → 0 ≤ h → γ * h ^ 9 ≤ 1 → Cf * p ^ 2 * γ ≤ 1 / 2 →
    ∀ {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m),
      -- the factors of the block
      (∀ i, Measurable[sigmaIoc M L m] (blockFresh M hs i)) →
      (∀ i, Measurable[sigmaIoc M L' m] (laggedFactor M hs i)) →
      (∀ i, Indep (MeasurableSpace.comap (blockFresh M hs i) inferInstance)
        (sigmaLE M L Set.univ) M.P.toMeasure) →
      (∀ i, Indep (MeasurableSpace.comap (laggedFactor M hs i) inferInstance)
        (sigmaLE M L' Set.univ) M.P.toMeasure) →
      (∀ i, eLpNorm (fun ω ↦ matrixOperatorNorm (laggedFactor M hs i ω - 1)) 4 M.P.toMeasure ^ 2 ≤
        ENNReal.ofReal (B * γ * (j + 1) * h)) →
      (∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p * matrixOperatorNorm
        (laggedFactor M hs i ω - 1))) ∂M.P.toMeasure) ≤ ENNReal.ofReal A) →
      (∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) →
      (∀ i, matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) ≤ K₀ * γ * h ^ 4) →
      (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ •
        (∑ᶠ i, ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) = meanSlope M hs • (1 : Mat d) →
    ∀ {mult : ℝ}, 1 ≤ mult →
      (∀ (i : pairIndex d n L' L m) (ζ : Vec d),
        |(∫ ω, vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) ζ) ^ p ∂M.P.toMeasure) -
          mult * vecNorm ζ ^ p| ≤ Cf * p ^ 2 * γ * vecNorm ζ ^ p) →
    -- the vectors and their two identities
    ∀ (x c f v w : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Vec d),
      (∀ i y ω, matVecMul (matTranspose (1 + blockFresh M hs i ω)) (c i y ω) =
        matVecMul (matTranspose (laggedFactor M hs i ω)) (x i y ω) + v i y ω) →
      (∀ i y ω, f i y ω = matVecMul (matTranspose (1 + blockFresh M hs i ω)) (c i y ω) +
        matVecMul (matTranspose (coarseSlope M hs i ω)) (x i y ω) + w i y ω) →
      (∀ i y, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] (x i y)) →
      (∀ i y, Measurable[sigmaLE M L Set.univ] (c i y)) →
      (∀ i y, AEMeasurable (f i y) M.P.toMeasure) →
    -- their moments
    ∀ {S₀ S₁ S₂ : ℝ≥0∞}, S₀ < ⊤ → S₀.toReal ≤ 2 * S₁.toReal →
      (∀ i y, Integrable (fun ω ↦ vecNorm (x i y ω) ^ p) M.P.toMeasure) →
      (∀ i, cellAvg _ (fun y ↦ ∫ ω, vecNorm (x i y ω) ^ p ∂M.P.toMeasure) = S₀.toReal) →
      (∀ i i' (T : Mat d),
        cellAvg _ (fun y ↦ ∫ ω, matInner (recurrenceTest p (x i y ω) 1) T ∂M.P.toMeasure) =
          cellAvg _ (fun y ↦ ∫ ω, matInner (recurrenceTest p (x i' y ω) 1) T ∂M.P.toMeasure)) →
      (∀ i y, Integrable (fun ω ↦ vecNorm (c i y ω) ^ p) M.P.toMeasure) →
      pairCellAvg (fun i y ↦ ∫ ω, vecNorm (c i y ω) ^ p ∂M.P.toMeasure) = S₁.toReal →
      S₂ = ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ vecNorm (f i y ω) ^ p) ∂M.P.toMeasure →
    -- the remainders and the decoupling
      (∀ q : ℝ, 2 ≤ q → q ≤ p →
        (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
          Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
            vecNorm (x i y ω) ^ (p - q) *
              (vecNorm (v i y ω) + matrixOperatorNorm (coarseSlope M hs i ω) *
                vecNorm (x i y ω)) ^ q) ∂M.P.toMeasure) ≤
          ENNReal.ofReal ((D * Real.sqrt (q * γ)) ^ q) * S₀) →
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦ vecNorm (w i y ω) ^ p) ∂M.P.toMeasure) ≤
        ENNReal.ofReal ((D * p * γ) ^ p) * S₀ →
      Integrable (fun ω ↦ pairCellAvg fun i y ↦
        matInner (recurrenceTest p (x i y ω) (laggedFactor M hs i ω))
          (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) M.P.toMeasure →
      |∫ ω, pairCellAvg (fun i y ↦ matInner (recurrenceTest p (x i y ω) (laggedFactor M hs i ω))
          (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) ∂M.P.toMeasure| ≤
        Cd * p * γ * S₀.toReal →
    S₂ < ⊤ ∧ |S₂.toReal - mult * S₁.toReal - p * meanSlope M hs * S₀.toReal| ≤
      C * p ^ 2 * γ * S₁.toReal := by
  obtain ⟨Cr, hCr, HR⟩ := recurrence_family_remainders D A hD hA
  let Cmean := (d : ℝ) * K₀ * Real.sqrt (B * (j + 1)) * Real.sqrt A
  have hCmean : 0 ≤ Cmean := by dsimp [Cmean]; positivity
  refine ⟨Cf + 2 * (Cr + Cd + Cmean), by linarith only [hCf, hCr, hCd, hCmean], ?_⟩
  intro M γ p h hγ hp hpsqrt hp5 hpg hh hsmall hFreshSmall n L' L m hs hT hP hiT hiP hfour hexp hS
    hKsize hKmean mult hmult hfix x c f v w hidv hidw hx hc hf S₀ S₁ S₂ hS₀ hSS hxI hxD hstat hcI
    hcD hS₂ hMix hW hDecI hDec
  let : NeZero d := neZero_of_model M
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hPae (i : pairIndex d n L' L m) : AEMeasurable (laggedFactor M hs i) M.P.toMeasure :=
    recurrence_aemeasurable_sigmaIoc (hP i)
  have hTae (i : pairIndex d n L' L m) : AEMeasurable (fun ω ↦ 1 + blockFresh M hs i ω) M.P.toMeasure :=
    (recurrence_aemeasurable_sigmaIoc (hT i)).const_add 1
  have hKae (i : pairIndex d n L' L m) : AEMeasurable (coarseSlope M hs i) M.P.toMeasure :=
    (hS i).1.aemeasurable
  have hxae (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) : AEMeasurable (x i y) M.P.toMeasure :=
    NullMeasurable.aemeasurable ((hx i y).mono (Root.sigmaLE_le_completedSigma M L' _) le_rfl)
  have hcae (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) : AEMeasurable (c i y) M.P.toMeasure :=
    NullMeasurable.aemeasurable ((hc i y).mono (Root.sigmaLE_le_completedSigma M L _) le_rfl)
  have hr (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) := family_remainders_aemeasurable (hTae i) (hPae i)
    (hKae i) (hxae i y) (hcae i y) (hf i y) (hidv i y) (hidw i y)
  have hind (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) := recurrence_indepFun_sigmaLE (hiP i) (hx i y)
  have hS0 := recurrence_family_majorant_bound hp0 hPae x hxae hind hxI hxD hA0 hexp
  rw [ENNReal.ofReal_toReal hS₀.ne] at hS0
  have hErr := HR hγ hp hpsqrt hp5 hpg (laggedFactor M hs) (coarseSlope M hs)
    (fun i ω ↦ 1 + blockFresh M hs i ω) x c f v w hidv hidw hPae hTae hKae hxae hcae hf
    (fun i y ↦ (hr i y).1) (fun i y ↦ (hr i y).2) S₀ hS₀ hS0 hMix hW
  rw [← hS₂] at hErr
  have hFresh := (recurrence_fresh_family M (zero_lt_two.trans_le hp) hs c hc hcI hT hiT hcD
    (lt_of_le_of_lt hFreshSmall (lt_of_lt_of_le (by norm_num) hmult)) hfix).2
  have hMean := recurrence_family_mean_linear_term hp hPae x hxae hind hxI hxD hstat
    (show 0 ≤ B * γ * (j + 1) * h by positivity) hA0 hfour hexp _ hKsize hKmean
  have hcoef : (d : ℝ) * (p - 1) * (K₀ * γ * h ^ 4) *
      Real.sqrt (B * γ * (j + 1) * h) * Real.sqrt A ≤ Cmean * p * γ :=
    recurrence_linear_constant (A := A) (Nat.cast_nonneg d) hp hγ.le hh hB hK₀ (Nat.cast_nonneg j)
      hsmall
  have hMeanErr := hMean.2.trans (mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg)
  have hLin := recurrence_linear_combine M hs
    (fun i y ω ↦ recurrenceTest p (x i y ω) (laggedFactor M hs i ω)) _
    hDecI (recurrence_integrable_pairCellAvg hMean.1) hDec hMeanErr
  exact ⟨hErr.1, family_combine hp0 hγ.le (zero_le_one.trans hCr) hCd hCmean hSS hErr.2 hFresh hLin⟩

end AnomalousScaling.Proof
