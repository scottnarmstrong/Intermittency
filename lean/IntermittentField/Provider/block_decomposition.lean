module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.Design_IsUniform
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Frozen.Defs.structureFn
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.covTensor
import IntermittentField.Block.Decoupling.Main
import IntermittentField.Block.Factors.Fresh
import IntermittentField.Block.Factors.Indep
import IntermittentField.Block.Factors.Lagged
import IntermittentField.Block.Factors.Mean
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Block.Objects.Sig
import IntermittentField.Block.Remainders.Main

/-! Proof of `IntermittentField.block_decomposition`, Theorem 4.3(1)–(6): the shared witnesses are
the block objects `bkobjT`, `bkobjP`, `bkobjSig`; (1)–(5) are the factor and remainder bounds, with
the maximum of their constants, and (6) is `bkdec_decoupling` with trivial extra randomness. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

noncomputable section

variable {d : ℕ}

theorem block_decomposition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
      haveI := neZero_of_model M
      let h := blockLength κ γ
      let L := m - h
      let L' := L - j₀ * h
      ∃ (T : Vec d → (ℤ → ShellField d) → Mat d)
        (P Sig : Vec d × Vec d → (ℤ → ShellField d) → Mat d),
        (∀ z, Measurable (T z)) ∧ (∀ i, Measurable (P i)) ∧ (∀ i, Measurable (Sig i)) ∧
        -- (1) Independence.
        (∀ i ∈ pairIndex d nflat L' L m,
          IndepFun (T (latticePt nflat i.1))
            (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
                cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt nflat i.1) (L - 2)}) ↦
              cubeMatrix M.nu_pos L (latticePt nflat i.1) (cube (latticePt c.1.1 c.1.2) c.1.1) ω)
            M.P.toMeasure ∧
          IndepFun (P (latticePt nflat i.1, latticePt nflat i.2))
            (fun ω (c : {c : ℤ × (Fin d → ℤ) // nflat ≤ c.1 ∧
                cube (latticePt c.1 c.2) c.1 ⊆ cube (latticePt nflat i.2) (L' - 2)}) ↦
              cubeMatrix M.nu_pos L' (latticePt nflat i.2) (cube (latticePt c.1.1 c.1.2) c.1.1) ω)
            M.P.toMeasure) ∧
        -- (2) Fresh factor.
        (∀ i ∈ pairIndex d nflat L' L m,
          IdentDistrib (fun ω ↦ -T (latticePt nflat i.1) ω) (T (latticePt nflat i.1))
            M.P.toMeasure M.P.toMeasure ∧
          ∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (T (latticePt nflat i.1) ω) ^ 4)
              ∂M.P.toMeasure ≤ ENNReal.ofReal (C * (γ * h) ^ 2) ∧
          ∀ a b c e : Fin d,
            |MatrixChaos.covTensor M.P.toMeasure (T (latticePt nflat i.1)) a b c e -
              Real.log (profile M.nu γ cstar m / profile M.nu γ cstar L) *
                MatrixChaos.chat d a b c e| ≤ C * γ) ∧
        -- (3) Lagged factor.
        (∀ i ∈ pairIndex d nflat L' L m,
          Integrable (P (latticePt nflat i.1, latticePt nflat i.2)) M.P.toMeasure ∧
          ∫ ω, P (latticePt nflat i.1, latticePt nflat i.2) ω ∂M.P.toMeasure = 1 ∧
          ∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
              (P (latticePt nflat i.1, latticePt nflat i.2) ω - 1) ^ 2) ∂M.P.toMeasure ≤
            ENNReal.ofReal (C * γ * h)) ∧
        -- (4) Remainders, (4.1) and (4.2).
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          ∀ n : ℤ, nflat ≤ n → n + 2 + j₁ * h ≤ m → ∀ hn : n + 2 ≤ L',
            ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
                matInner (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                      (1 + T (latticePt n i.1.1) ω) -
                    cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      P (latticePt n i.1.1, latticePt n i.1.2) ω)
                  (cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                      (1 + T (latticePt n i.1.1) ω) -
                    cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      P (latticePt n i.1.1, latticePt n i.1.2) ω) +
                matInner (cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      Sig (latticePt n i.1.1, latticePt n i.1.2) ω)
                  (cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      Sig (latticePt n i.1.1, latticePt n i.1.2) ω)) ∂M.P.toMeasure ≤
              ENNReal.ofReal (C * γ) * structureFn M e' 2 L' n hn ∧
            ∫⁻ ω, ENNReal.ofReal (pairCellAvg (n := n) (L' := L') (L := L) (m := m) fun i y ↦
                matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
                    cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                      (1 + T (latticePt n i.1.1) ω) -
                    cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      Sig (latticePt n i.1.1, latticePt n i.1.2) ω)
                  (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
                    cubeMatrix M.nu_pos L (latticePt n i.1.1) (cube (latticePt n y) n) ω *
                      (1 + T (latticePt n i.1.1) ω) -
                    cubeMatrix M.nu_pos L' (latticePt n i.1.2) (cube (latticePt n y) n) ω *
                      Sig (latticePt n i.1.1, latticePt n i.1.2) ω)) ∂M.P.toMeasure ≤
              ENNReal.ofReal (C * γ ^ 2) * structureFn M e' 2 L' n hn) ∧
        -- (5) Mean of the correction.
        (∀ i ∈ pairIndex d nflat L' L m,
          Integrable (Sig (latticePt nflat i.1, latticePt nflat i.2)) M.P.toMeasure ∧
          Book.Ch02.matrixOperatorNorm
              (∫ ω, Sig (latticePt nflat i.1, latticePt nflat i.2) ω ∂M.P.toMeasure) ≤
            C * γ * h ^ 4) ∧
        (∃ μ : ℝ, ((Nat.card (pairIndex d nflat L' L m) : ℝ)⁻¹ •
            ∑ᶠ i : pairIndex d nflat L' L m,
              ∫ ω, Sig (latticePt nflat i.1.1, latticePt nflat i.1.2) ω ∂M.P.toMeasure) =
            μ • (1 : Mat d) ∧
          |meanFactor M L' * μ - (meanFactor M m - meanFactor M L)| ≤ C * γ) ∧
        -- (6) Decoupling, (4.3') `e.block.decoupling`.
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.IsUniform → D.HasMarginalConstant K →
          (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * h ≤ m →
          ∀ hD : ∀ j, D.slot j + 2 ≤ L',
          ∀ (Θ : (Fin r → Mat d) × Mat d → (Fin r → Mat d)) (AΘ LΘ : ℝ), Measurable Θ →
            (∀ x, Real.sqrt (∑ j, matInner (Θ x j) (Θ x j)) ≤ AΘ) →
            (∀ U A A', Real.sqrt (∑ j, matInner (Θ (U, A) j - Θ (U, A') j)
                (Θ (U, A) j - Θ (U, A') j)) ≤
              LΘ * Real.sqrt (∑ j, matInner (U j) (U j)) *
                Book.Ch02.matrixOperatorNorm (A - A')) →
            let Ui : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → ((j : Fin r) →
                cellIndex d (D.slot j) D.ambient) → (ℤ → ShellField d) → Fin r → Mat d :=
              fun i x Tq ω j ↦ (meanFactor M L)⁻¹ • cubeMatrix M.nu_pos L'
                (latticePt D.ambient i.2) (cube (latticePt D.ambient x +
                  latticePt (D.slot j) (Tq j : Fin d → ℤ)) (D.slot j)) ω
            let F : (ℤ → ShellField d) → ℝ := fun ω ↦
              pairCellAvg (n := D.ambient) (L' := L') (L := L) (m := m) fun i x ↦
                ∑' Tq, (D.law Tq).toReal * ∑ j, matInner
                  (Θ (Ui i.1 x Tq ω, P (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω) j)
                  (Ui i.1 x Tq ω j * (Sig (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω -
                    ∫ ω', Sig (latticePt D.ambient i.1.1, latticePt D.ambient i.1.2) ω'
                      ∂M.P.toMeasure))
            Integrable F M.P.toMeasure ∧
              ENNReal.ofReal |∫ ω, F ω ∂M.P.toMeasure| ≤
                ENNReal.ofReal (C * K * γ * (AΘ + LΘ)) * ∑ j, structureFn M e' 2 L' (D.slot j) (hD j)) :=
  by
  obtain ⟨H₁, hH₁, J₁, aI⟩ := bkfac_indep d hd cstar hcstar κ hκ
  obtain ⟨H₂, hH₂, J₂, aF⟩ := bkfac_fresh d hd cstar hcstar κ hκ
  obtain ⟨H₃, hH₃, J₃, aL⟩ := bkfac_lagged d hd cstar hcstar κ hκ
  obtain ⟨H₄, hH₄, J₄, aR⟩ := bkrem_remainders d hd cstar hcstar κ hκ
  obtain ⟨H₅, hH₅, J₅, aM⟩ := bkfac_mean d hd cstar hcstar κ hκ
  obtain ⟨H₆, hH₆, J₆, aD⟩ := bkdec_decoupling d hd cstar hcstar κ hκ
  refine ⟨max (max (max H₁ H₂) (max H₃ H₄)) (max H₅ H₆), by simp [hH₁],
    max (max (max J₁ J₂) (max J₃ J₄)) (max J₅ J₆), fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, aI⟩ := aI J j₀ j₁ (le_trans (by simp) hJ) hJ1 hj₀ hj₁
  obtain ⟨C₂, γ₂, hγ₂, aF⟩ := aF J j₀ j₁ (le_trans (by simp) hJ) hJ1 hj₀ hj₁
  obtain ⟨C₃, γ₃, hγ₃, aL⟩ := aL J j₀ j₁ (le_trans (by simp) hJ) hJ1 hj₀ hj₁
  obtain ⟨C₄, γ₄, hγ₄, aR⟩ := aR J j₀ j₁ (le_trans (by simp) hJ) hJ1 hj₀ hj₁
  obtain ⟨C₅, γ₅, hγ₅, aM⟩ := aM J j₀ j₁ (le_trans (by simp) hJ) hJ1 hj₀ hj₁
  obtain ⟨C₆, γ₆, hγ₆, aD⟩ := aD J j₀ j₁ (le_trans (by simp) hJ) hJ1 hj₀ hj₁
  refine ⟨max (max (max C₂ C₃) (max C₄ C₅)) C₆,
    min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min γ₅ γ₆),
    lt_min (lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hγ₄)) (lt_min hγ₅ hγ₆), ?_⟩
  intro R hR0 γ hγ hγle hH M hM hrot nflat hflat m hm
  have hHi (Hi : ℝ) (hi : Hi ≤ max (max (max H₁ H₂) (max H₃ H₄)) (max H₅ H₆)) :
      Hi * (1 + R) ≤ blockLength κ γ :=
    (mul_le_mul_of_nonneg_right hi (by linarith)).trans hH
  have hγ₁le : γ ≤ γ₁ := by simp only [le_min_iff] at hγle; tauto
  have hγ₂le : γ ≤ γ₂ := by simp only [le_min_iff] at hγle; tauto
  have hγ₃le : γ ≤ γ₃ := by simp only [le_min_iff] at hγle; tauto
  have hγ₄le : γ ≤ γ₄ := by simp only [le_min_iff] at hγle; tauto
  have hγ₅le : γ ≤ γ₅ := by simp only [le_min_iff] at hγle; tauto
  have hγ₆le : γ ≤ γ₆ := by simp only [le_min_iff] at hγle; tauto
  have := neZero_of_model M
  have hh0 : (0 : ℝ) ≤ blockLength κ γ := by
    have : 0 ≤ blockLength κ γ := Int.ceil_nonneg
      (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
    exact_mod_cast this
  have hγ0 := hγ.le
  have hC₂ : C₂ ≤ max (max (max C₂ C₃) (max C₄ C₅)) C₆ := by simp
  have hC₃ : C₃ ≤ max (max (max C₂ C₃) (max C₄ C₅)) C₆ := by simp
  have hC₄ : C₄ ≤ max (max (max C₂ C₃) (max C₄ C₅)) C₆ := by simp
  have hC₅ : C₅ ≤ max (max (max C₂ C₃) (max C₄ C₅)) C₆ := by simp
  have hC₆ : C₆ ≤ max (max (max C₂ C₃) (max C₄ C₅)) C₆ := by simp
  obtain ⟨aM1, μ, hμ, hμ2⟩ := aM R hR0 γ hγ hγ₅le (hHi _ (by simp)) M hM hrot nflat hflat m hm
  intro h L L'
  have hh0' : (0 : ℝ) ≤ h := hh0
  refine ⟨bkobjT M m L, bkobjP M m L L', bkobjSig M m L L', fun z ↦ bkobj_measurable_T M m L z,
    fun i ↦ bkobj_measurable_P M m L L' i, fun i ↦ bkobj_measurable_Sig M m L L' i,
    aI R hR0 γ hγ hγ₁le (hHi _ (by simp)) M hM hrot nflat hflat m hm, ?_, ?_, ?_, ?_,
    ⟨μ, hμ, hμ2.trans (by gcongr)⟩, ?_⟩
  · intro i hi
    obtain ⟨a, b, c⟩ := aF R hR0 γ hγ hγ₂le (hHi _ (by simp)) M hM hrot nflat hflat m hm i hi
    exact ⟨a, b.trans (by gcongr), fun a' b' c' e ↦ (c a' b' c' e).trans (by gcongr)⟩
  · intro i hi
    obtain ⟨a, b, c⟩ := aL R hR0 γ hγ hγ₃le (hHi _ (by simp)) M hM hrot nflat hflat m hm i hi
    exact ⟨a, b, c.trans (by gcongr)⟩
  · intro e' he' n hnf hnm hn
    obtain ⟨a, b⟩ := aR R hR0 γ hγ hγ₄le (hHi _ (by simp)) M hM hrot nflat hflat m hm e' he' n hnf
      hnm hn
    exact ⟨a.trans (by gcongr), b.trans (by gcongr)⟩
  · intro i hi
    obtain ⟨a, b⟩ := aM1 i hi
    exact ⟨a, b.trans (by gcongr)⟩
  · intro e' he' r D K _ hK hslot hamb hDD Θ AΘ LΘ hΘm hA hL Ui F
    have hK0 : 0 ≤ K := by linarith [hK.1]
    have hA0 : 0 ≤ AΘ := (Real.sqrt_nonneg _).trans (hA (0, 0))
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      exact dc_zero _ F (fun ω ↦ by simp [F, pairCellAvg]) _
    have hL0 : 0 ≤ LΘ := by
      by_contra hneg
      have hpos : (0 : ℝ) < matInner (1 : Mat d) 1 := by
        simp only [matInner, matTranspose, Matrix.transpose_one, mul_one, Matrix.trace_one,
          Fintype.card_fin]
        exact_mod_cast (by omega : 0 < d)
      have hs : 0 < Real.sqrt (∑ _j : Fin r, matInner (1 : Mat d) 1) :=
        Real.sqrt_pos.2 (Finset.sum_pos (fun _ _ ↦ hpos) ⟨⟨0, hr⟩, Finset.mem_univ _⟩)
      have hop : 1 ≤ Book.Ch02.matrixOperatorNorm ((1 : Mat d) - 0) := by simp
      have := (Real.sqrt_nonneg _).trans (hL (fun _ ↦ 1) 1 0)
      nlinarith [mul_pos hs (by linarith : (0 : ℝ) < Book.Ch02.matrixOperatorNorm ((1 : Mat d) - 0))]
    have key : Integrable (fun z : (ℤ → ShellField d) × PUnit ↦ F z.1)
        (M.P.toMeasure.prod (Measure.dirac PUnit.unit)) ∧
        ENNReal.ofReal |∫ z, F z.1 ∂(M.P.toMeasure.prod (Measure.dirac PUnit.unit))| ≤
          ENNReal.ofReal (C₆ * K * γ * (AΘ + LΘ)) *
            ∑ j, structureFn M e' 2 L' (D.slot j) (hDD j) :=
      aD R hR0 γ hγ hγ₆le (hHi _ (by simp)) M hM hrot nflat hflat m hm e' he' r D K hK hslot hamb
        hDD PUnit (Measure.dirac PUnit.unit) (fun _ _ _ _ p ↦ Θ p) AΘ LΘ hA0 hL0
        (fun _ _ _ ↦ hΘm.comp measurable_snd) (fun _ _ _ _ p ↦ hA p)
        (fun _ _ _ _ U A A' ↦ hL U A A')
    rw [Measure.prod_dirac] at key
    have hf : Measurable fun ω : ℤ → ShellField d ↦ (ω, PUnit.unit) :=
      measurable_id.prodMk measurable_const
    refine ⟨(integrable_map_measure key.1.aestronglyMeasurable hf.aemeasurable).1 key.1, ?_⟩
    have h2 := key.2
    rw [integral_map hf.aemeasurable key.1.aestronglyMeasurable] at h2
    have hKγ : 0 ≤ K * γ * (AΘ + LΘ) := by positivity
    have hle : C₆ * K * γ * (AΘ + LΘ) ≤
        max (max (max C₂ C₃) (max C₄ C₅)) C₆ * K * γ * (AΘ + LΘ) := by
      nlinarith [mul_le_mul_of_nonneg_right hC₆ hKγ]
    exact h2.trans (by gcongr)

end

end IntermittentField.Provider
