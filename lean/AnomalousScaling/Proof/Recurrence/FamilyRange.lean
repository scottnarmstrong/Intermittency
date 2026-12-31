module

public import AnomalousScaling.Model.Block.Means
public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.Family
import AnomalousScaling.Proof.Recurrence.FreshBlock
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# The recurrence for arbitrary families, in the range

The estimates of the factors of a residue block (fresh field, independence, mean of the coarse
slope) verify the hypotheses of `recurrence_of_family` which do not concern the vectors, for
every pair in the range of Definition 3.1. The cell observations (Proposition 4.1) and the
increment vectors (AZ, Proposition 14.18) are the two families it is used for.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (vecNorm matrixOperatorNorm)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

variable {d : ℕ} {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {κ : ℝ} (hκ : 2 / 3 < κ) {J j J₀ : ℕ} (hJ₀ : J₀ = j + J + 1) {Cf cf cb γb A B Cm γm D Cd : ℝ}
    (hCf : 1 ≤ Cf) (hcf : 0 < cf) (hcf1 : cf ≤ 1)
    (HF : ∀ c : ℝ, 0 < c → c ≤ cf →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (l : ℤ) (x : Vec d) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      (∀ (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D),
        Measurable[sigmaIoc M (l - g) l] (freshMatrix M x l g D hD) ∧
        Measure.map (fun ω ↦ -freshMatrix M x l g D hD ω) M.P.toMeasure =
          Measure.map (freshMatrix M x l g D hD) M.P.toMeasure ∧
        SubGaussian.psi2Norm (fun ω ↦ Book.Ch02.matrixOperatorNorm (freshMatrix M x l g D hD ω))
          M.P.toMeasure ≤ ENNReal.ofReal (Cf * Real.sqrt (γ * g))) ∧
      ∀ (y : Vec d) (s : ℝ), 0 < s → s ≤ (3 : ℝ) ^ (l - g) → sideCube y s ⊆ cube x (l - 2) →
      ∀ hQ : MeasurableSet (sideCube y s) ∧ sideCube y s ⊆ cube x l ∧ 0 < volume (sideCube y s),
        (∀ i₁ i₂ i₃ i₄ : Fin d, |∫ ω, freshMatrix M x l g _ hQ ω i₁ i₂ *
            freshMatrix M x l g _ hQ ω i₃ i₄ ∂M.P.toMeasure -
          tau M.nu γ cstar (l - g) g * freshC d i₁ i₂ i₃ i₄| ≤ Cf * γ) ∧
        ∀ ζ : Vec d, |∫ ω, Book.Ch02.vecNorm (matVecMul (matTranspose
            (1 + freshMatrix M x l g _ hQ ω)) ζ) ^ p ∂M.P.toMeasure -
          Real.exp (growthExponent d p * tau M.nu γ cstar (l - g) g) * Book.Ch02.vecNorm ζ ^ p| ≤
          Cf * p ^ 2 * γ * Book.Ch02.vecNorm ζ ^ p)
    (HI : ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      haveI := neZero_of_model M
      ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
        L = residueScale n (blockLength κ M.gamma) r (b - 1) →
        L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
      ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
        Measurable[sigmaIoc M L m] (blockFresh M hs i) ∧
        Measurable[sigmaIoc M L' m] (laggedFactor M hs i) ∧
        Measurable[sigmaLE M L (cube (latticePt n i.1.1) L)]
          (fun ω (y : {y : Fin d → ℤ // y - i.1.1 ∈ cellIndex d n (L - 2)}) ↦
            cellMatrix M.nu_pos (hs.1.trans hs.2.1) y.2 ω) ∧
        Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
          (fun ω (y : pairCells d n L' i.1) ↦ grandCell M hs y ω) ∧
        Indep (MeasurableSpace.comap (blockFresh M hs i) inferInstance) (sigmaLE M L Set.univ)
          M.P.toMeasure ∧
        Indep (MeasurableSpace.comap (laggedFactor M hs i) inferInstance) (sigmaLE M L' Set.univ)
          M.P.toMeasure)
    (hcb : 0 < cb) (hγb : 0 < γb) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (HB : ∀ γ : ℝ, 0 < γ → γ ≤ γb → γ ≤ 1 / 256 →
    ∀ p' : ℝ, 1 ≤ p' → p' ^ 2 * γ * (j + 1) * blockLength κ γ ≤ cb →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ), L' < k → k ≤ m →
      ∫ ω, laggedFactor M hs i ω ∂M.P.toMeasure = 1 ∧
      AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) 4
          M.P.toMeasure ^ 2 ≤ ENNReal.ofReal (B * γ * (j + 1) * blockLength κ γ) ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
        ENNReal.ofReal (B * Real.sqrt γ) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p' *
          (Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1) +
            Book.Ch02.matrixOperatorNorm (blockFresh M hs i ω) +
            Book.Ch02.matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure ≤
        ENNReal.ofReal A)
    (hγm : 0 < γm)
    (HM : ∀ γ : ℝ, 0 < γ → γ ≤ γm → γ ≤ 1 / 256 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) ∧
      (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ •
          ∑ᶠ i : pairIndex d n L' L m, ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure =
        meanSlope M hs • (1 : Mat d) ∧
      |meanSlope M hs| ≤ ⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) ∧
      (⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) ≤
        Cm * γ * blockLength κ γ ^ 4 ∧
      |(1 + betaAt M L') * meanSlope M hs - betaAt M m + betaAt M L| ≤ Cm * γ)

include hcstar hκ hJ₀ hCf hcf hcf1 HF HI hcb hγb HB hγm HM in
/-- The hypotheses of `recurrence_of_family` which do not concern the vectors, in the range. The
threshold `c₀` depends only on the constants of the fresh field and of the independence. -/
theorem recurrence_factors_in_range :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    (p * Real.sqrt γ ≤ 1 ∧ (p + 5) * γ ≤ 1 ∧ p ^ 2 * γ ≤ 1 ∧
      γ * ((blockLength κ γ).toNat : ℝ) ^ 9 ≤ 1 ∧ Cf * p ^ 2 * γ ≤ 1 / 2) ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ i, Measurable[sigmaIoc M L m] (blockFresh M hs i)) ∧
      (∀ i, Measurable[sigmaIoc M L' m] (laggedFactor M hs i)) ∧
      (∀ i, Indep (MeasurableSpace.comap (blockFresh M hs i) inferInstance)
        (sigmaLE M L Set.univ) M.P.toMeasure) ∧
      (∀ i, Indep (MeasurableSpace.comap (laggedFactor M hs i) inferInstance)
        (sigmaLE M L' Set.univ) M.P.toMeasure) ∧
      (∀ i, eLpNorm (fun ω ↦ matrixOperatorNorm (laggedFactor M hs i ω - 1)) 4 M.P.toMeasure ^ 2 ≤
        ENNReal.ofReal (B * γ * (j + 1) * (blockLength κ γ).toNat)) ∧
      (∀ i, (∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p * matrixOperatorNorm
        (laggedFactor M hs i ω - 1))) ∂M.P.toMeasure) ≤ ENNReal.ofReal A) ∧
      (∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) ∧
      (∀ i, matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) ≤
        max 1 Cm * γ * ((blockLength κ γ).toNat : ℝ) ^ 4) ∧
      (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ •
        (∑ᶠ i, ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) = meanSlope M hs • (1 : Mat d) ∧
      1 ≤ Real.exp (growthExponent d p * tau M.nu γ cstar L (blockLength κ γ).toNat) ∧
      ∀ (i : pairIndex d n L' L m) (ζ : Vec d),
        |(∫ ω, vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) ζ) ^ p ∂M.P.toMeasure) -
          Real.exp (growthExponent d p * tau M.nu γ cstar L (blockLength κ γ).toNat) *
            vecNorm ζ ^ p| ≤ Cf * p ^ 2 * γ * vecNorm ζ ^ p := by
  classical
  let K := max 1 Cm
  let c₀ := min cf (min (cb / (j + 1)) (1 / (2 * Cf)))
  have hc₀ : 0 < c₀ := by
    simp only [c₀, lt_min_iff, hcf, true_and]
    constructor <;> positivity
  have hc₀1 : c₀ ≤ 1 := (min_le_left _ _).trans hcf1
  refine ⟨c₀, hc₀, hc₀1, ?_⟩
  intro c hc hcc
  rcases (show c ≤ cf ∧ c ≤ cb / (j + 1) ∧ c ≤ 1 / (2 * Cf) by
    simpa only [c₀, le_min_iff] using hcc) with ⟨hcf', hcb', hsmallF⟩
  obtain ⟨γf, hγf, hγfmax, HF⟩ := HF c hc hcf'
  obtain ⟨γh, hγh, _, Hh⟩ := Range.exists_block_length_threshold hκ 0
    (a := 1) (by norm_num) 9 (c' := 1) (by norm_num)
  let γ₀ := min γf (min γb (min γm γh))
  have hγ₀ : 0 < γ₀ := by simp only [γ₀, lt_min_iff, hγf, hγb, hγm, hγh, and_self]
  have hγmax₀ : γ₀ ≤ 1 / 256 := (min_le_left _ _).trans hγfmax
  refine ⟨γ₀, hγ₀, hγmax₀, ?_⟩
  intro γ p hr
  obtain ⟨hh, h4, hph, hpg, hpsqrt, hp5⟩ :=
    recurrence_blockLength_range hκ hc (hcc.trans hc₀1) hγmax₀ hr
  obtain ⟨hγ, hγle, hp, hpRange⟩ := hr
  have hγmax := hγle.trans hγmax₀
  rcases (show γ ≤ γf ∧ γ ≤ γb ∧ γ ≤ γm ∧ γ ≤ γh by
    simpa only [γ₀, le_min_iff] using hγle) with ⟨hγf', hγb', hγm', hγh'⟩
  let h := (blockLength κ γ).toNat
  have hhR : (blockLength κ γ : ℝ) = h := by exact_mod_cast hh.symm
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hsmall : γ * (h : ℝ) ^ 9 ≤ 1 := by
    simpa [Real.rpow_ofNat] using (Hh γ hγ hγh' h hh).2
  have hcn : c ^ 2 ≤ c := by
    rw [sq]; exact mul_le_of_le_one_left hc.le (hcc.trans hc₀1)
  have hBand : p ^ 2 * γ * (j + 1) * (blockLength κ γ : ℝ) ≤ cb := by
    rw [hhR, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (hph.trans hcn) (by positivity)).trans
      ((le_div_iff₀ (by positivity : 0 < (j : ℝ) + 1)).mp hcb')
  have hFreshSmall : Cf * p ^ 2 * γ ≤ 1 / 2 := by
    have hph' : p ^ 2 * γ ≤ c ^ 2 := (le_mul_of_one_le_right
      (mul_nonneg (sq_nonneg _) hγ.le) hh1).trans hph
    have hx : c * (2 * Cf) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * Cf)).mp hsmallF
    have hy := mul_le_mul_of_nonneg_left (hph'.trans hcn) (show 0 ≤ Cf by linarith)
    nlinarith only [hx, hy]
  have hfRange : (γ, p) ∈ admissibleRange κ c γf := ⟨hγ, hγf', hp, hpRange⟩
  refine ⟨⟨hpsqrt, hp5, hpg, hsmall, hFreshSmall⟩, ?_⟩
  intro M hM hR n r b hb m L L' hm hL hL' hs
  let : NeZero d := neZero_of_model M
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hGap : m - L = (h : ℤ) := calc
    m - L = blockLength κ M.gamma := by
      rw [hm, hL, residueScale, residueScale]
      ring
    _ = (h : ℤ) := by rw [hM.1, hh]
  have hspan : L' < m := by omega
  have hgh : (h : ℤ) ≤ J₀ * blockLength κ γ := by
    rw [← hh]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ J₀ by omega))
  let I := pairIndex d n L' L m
  have hInd := HI γ hγ hγmax M hM hR n r b hb m L L' hm hL hL' hs
  have hLag := fun i : I ↦ HB γ hγ hγb' hγmax p (by linarith) hBand M hM hR n r b hb
    m L L' hm hL hL' hs i m hspan le_rfl
  have hExp (i : I) : (∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p * Book.Ch02.matrixOperatorNorm
      (laggedFactor M hs i ω - 1))) ∂M.P.toMeasure) ≤ ENNReal.ofReal A := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans
      (hLag i).2.2.2.2
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Book.Ch02.matrixOperatorNorm_nonneg _) |>.trans
      (le_add_of_nonneg_right (Book.Ch02.matrixOperatorNorm_nonneg _))) (by positivity)
  have hiP := fun i : I ↦ (hInd i).2.1
  have hiIP := fun i : I ↦ (hInd i).2.2.2.2.2
  have hData := HM γ hγ hγm' hγmax M hM hR n r b hb m L L' hm hL hL' hs
  let K_i (i : I) := ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure
  have hSize (i : I) : Book.Ch02.matrixOperatorNorm (K_i i) ≤ K * γ * (h : ℝ) ^ 4 := by
    let : Finite I := finite_pairIndex d n L' L m
    have hbi : BddAbove (Set.range (fun i : I ↦ Book.Ch02.matrixOperatorNorm (K_i i))) :=
      (Set.finite_range _).bddAbove
    refine ((le_ciSup hbi i).trans hData.2.2.2.1).trans ?_
    rw [hhR]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ.le) (by positivity)
  let mult := Real.exp (growthExponent d p * tau M.nu γ cstar L h)
  have hmult : 1 ≤ mult := Real.one_le_exp_iff.mpr (mul_nonneg
    (by unfold growthExponent; positivity) (recurrence_tau_nonneg _ _ _ hγ hcstar.1 L h))
  have hFixed (i : I) (x : Vec d) :
      |(∫ ω, Book.Ch02.vecNorm (matVecMul (matTranspose (1 + blockFresh M hs i ω)) x) ^ p
          ∂M.P.toMeasure) - mult * Book.Ch02.vecNorm x ^ p| ≤
        Cf * p ^ 2 * γ * Book.Ch02.vecNorm x ^ p := by
    obtain ⟨hQ, hside, hsub, hmatrix⟩ := recurrence_blockFresh_geometry M hs i h hGap
    have hF := (HF γ p hfRange M hM hR m (latticePt n 0) h (by omega) hgh).2
      (latticePt n i.1.1) ((3 : ℝ) ^ (L - 2)) (by positivity) hside hsub hQ
    have hFx := hF.2 x
    rw [hmatrix, show m - (h : ℤ) = L by omega] at hFx
    exact hFx
  exact ⟨fun i ↦ (hInd i).1, hiP, fun i ↦ (hInd i).2.2.2.2.1, hiIP,
    fun i ↦ by simpa only [hhR] using (hLag i).2.2.1, hExp, hData.1, hSize, hData.2.1, hmult,
    hFixed⟩

include hcstar hκ hJ₀ hCf hcf hcf1 HF HI hcb hγb hA hB HB hγm HM in
/-- The recurrence of a residue block in the range, for every family of vectors with the two
identities and the decoupling (the conclusion of Lemma 14.11, which Lemma 14.12 derives), from the
estimates of the factors of the block. -/
theorem recurrence_of_family_in_range (hD : 1 ≤ D) (hCd : 0 ≤ Cd) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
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
    S₂ < ⊤ ∧ |S₂.toReal - Real.exp (growthExponent d p * tau M.nu γ cstar L (blockLength κ γ).toNat) *
        S₁.toReal - p * meanSlope M hs * S₀.toReal| ≤ C * p ^ 2 * γ * S₁.toReal := by
  obtain ⟨C, hC, HR⟩ := recurrence_of_family d j hD hA (zero_le_one.trans hB)
    (zero_le_one.trans hCf) hCd (zero_le_one.trans (le_max_left 1 Cm))
  obtain ⟨c₀, hc₀, hc₀1, H⟩ := recurrence_factors_in_range hcstar hκ hJ₀ hCf hcf hcf1 HF HI hcb hγb
    HB hγm HM
  refine ⟨C, c₀, hC, hc₀, hc₀1, fun c hc hcc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₀1, H⟩ := H c hc hcc
  refine ⟨γ₀, hγ₀, hγ₀1, fun γ p hr M hM hR n r b hb m L L' hm hL hL' hs ↦ ?_⟩
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, H⟩ := H γ p hr
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := H M hM hR n r b hb m L L' hm hL hL' hs
  exact HR M hr.1 hr.2.2.1 h1 h2 h3 (Nat.cast_nonneg _) h4 h5 hs k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11

end AnomalousScaling.Proof
