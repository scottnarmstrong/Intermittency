module

public import MatrixChaos.Lengths.GramSde.Eq.Sym
public import MatrixChaos.Lengths.GramSde.Eq.StepR
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Brownian.Sde.Basic
import MatrixChaos.Frozen.exists_integral_frobNorm_rpow_leftBrownian_le
import MatrixChaos.Lengths.GramSde.Eq.Restart
import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Common.Law.Convergence
import Mathlib.Tactic.Module

/-! # The product rule for the Gram matrix of the left Brownian motion

`sections/06-pf-brownian.tex:47`: for a continuous version `Y` of `𝐇` and `𝐒 = (𝐆 + 𝐆ᵗ)/2`, with
`κ = β² c(𝖢)`, `e^{-κt} Y_tᵗ Y_t - Id = ∫_0^t 2β e^{-κs} Y_sᵗ d𝐒_s Y_s`
as an `L²` limit of Riemann sums. The discrete route (no Itô formula): the restart identity
`Y_{s+δ} = U Y_s` with `U` independent of the past and `E[UᵗU] = e^{κδ}`, so that the defect of the
sum is a sum of orthogonal sandwiches `Y_jᵗ R_j Y_j` with `E|R_j|² = O(δ²)`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The algebra of one step: `Y_{j+1} = U Y_j`. -/
theorem gram_step_identity (Y U S : Matrix (Fin d) (Fin d) ℝ) (w1 w0 e c : ℝ) (he : w1 * e = w0) :
    w1 • ((U * Y)ᵀ * (U * Y)) - w0 • (Yᵀ * Y) - (c * w0) • (Yᵀ * S * Y) =
      Yᵀ * (w1 • (Uᵀ * U - e • (1 : Matrix (Fin d) (Fin d) ℝ)) - w0 • (c • S)) * Y := by
  subst he
  simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.mul_one, smul_sub, smul_smul]
  module

omit [IsProbabilityMeasure P] in
/-- The coordinates of `G` up to time `u ≤ t` are measurable for the augmented past at `t`. -/
theorem gram_measurable_augmented (hG : IsSlBrownian P G σS2 σΩ2) {u t : ℝ≥0} (h : u ≤ t) :
    Measurable[augmentedFiltration P G hG.measurable t] (G u) :=
  Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le u h le_rfl))

/-- A continuous version of `𝐇` is adapted to the augmented filtration of `G`. -/
theorem gram_adapted_version (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hY : IsContinuousVersion P Y (leftBrownian hG β)) (t : ℝ≥0) :
    Measurable[augmentedFiltration P G hG.measurable t] (Y t) := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact (stronglyMeasurable_augmentedFiltration_of_ae_eq hG.measurable (hY.1 t)
    (measurable_leftBrownian_augmentedFiltration hG β t) (hY.2.2 t)).measurable

/-- The energy of the defect of the Riemann sum of the product rule is `O(t² / N)`, uniformly in
`t ≤ T`. -/
theorem gram_productRule_energy (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β))
    (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ T → ∀ N : ℕ, 0 < N →
      (∀ i j, MemLp (fun ω => (stochSum 0 (gramSym G)
        (fun u ω => (2 * β * Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u))) • (Y u ω)ᵀ) Y 0 t N ω -
          (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω) - 1)) i j) 2 P) ∧
      energy P (fun ω => stochSum 0 (gramSym G)
        (fun u ω => (2 * β * Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * u))) • (Y u ω)ᵀ) Y 0 t N ω -
          (Real.exp (-(tensorC σS2 σΩ2 * β ^ 2 * t)) • ((Y t ω)ᵀ * Y t ω) - 1)) ≤ C / N := by
  have hκ : 0 ≤ tensorC σS2 σΩ2 * β ^ 2 := mul_nonneg (add_nonneg hS hΩ) (sq_nonneg _)
  set κ := tensorC σS2 σΩ2 * β ^ 2 with hκdef
  obtain ⟨M, hM⟩ := exists_integral_frobNorm_rpow_leftBrownian_le hd hS hΩ hne hG β 4 T
  obtain ⟨CR, hCR, HR⟩ := gram_remainder_energy hd hS hΩ hne hG β T
  set K : ℝ := κ * Real.exp (κ * T) with hK
  have hM4 : ∀ s : ℝ≥0, s ≤ T → Integrable (fun ω => frobNorm (Y s ω) ^ 4) P ∧
      ∫ ω, frobNorm (Y s ω) ^ 4 ∂P ≤ max M 0 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hM s hs
    simp only [Real.rpow_ofNat] at h1 h2
    have he : (fun ω => frobNorm (Y s ω) ^ 4) =ᵐ[P] fun ω => frobNorm (leftBrownian hG β s ω) ^ 4 :=
      (hY.2.2 s).mono fun ω (hω : Y s ω = leftBrownian hG β s ω) => by simp only [hω]
    exact ⟨h1.congr he.symm, (integral_congr_ae he).trans_le (h2.trans (le_max_left _ _))⟩
  refine ⟨max M 0 * CR * (1 + K ^ 2 * T) * T ^ 2, by positivity, ?_⟩
  intro t ht N hN
  have hNpos : (0 : ℝ≥0) < N := Nat.cast_pos.2 hN
  set δ : ℝ≥0 := t / N with hδdef
  let sj : ℕ → ℝ≥0 := fun j => j * t / N
  have hsj : ∀ j : ℕ, sj (j + 1) = sj j + δ := fun j => by
    simp only [sj, hδdef, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div]
  have hsjN : sj N = t := by
    simp only [sj]
    field_simp
  have hsj0 : sj 0 = 0 := by simp [sj]
  have hδt : δ ≤ t := by
    rw [hδdef]
    exact div_le_self zero_le (by exact_mod_cast hN)
  have hsjle : ∀ j ≤ N, sj j ≤ T := fun j hj => by
    calc sj j ≤ sj N := by
          simp only [sj]
          gcongr
      _ = t := hsjN
      _ ≤ T := ht
  set W : ℕ → ℝ := fun j => Real.exp (-(κ * sj j)) with hW
  set Yj : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun j => Y (sj j) with hYj
  set ΔS : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun k ω => gramSym G (sj (k + 1)) ω - gramSym G (sj k) ω
    with hΔS
  set Tn : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun j ω => W j • ((Yj j ω)ᵀ * Yj j ω) - 1 -
    ∑ k ∈ Finset.range j, (2 * β * W k) • ((Yj k ω)ᵀ * ΔS k ω * Yj k ω) with hTn
  set R : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun j => gramRemainder hG β (sj j) δ (W (j + 1)) (W j)
    with hR
  set X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun j ω => (Yj j ω)ᵀ * R j ω * Yj j ω with hX
  have hsum (ω : Ω) : stochSum 0 (gramSym G)
      (fun u ω => (2 * β * Real.exp (-(κ * u))) • (Y u ω)ᵀ) Y 0 t N ω =
      ∑ k ∈ Finset.range N, (2 * β * W k) • ((Yj k ω)ᵀ * ΔS k ω * Yj k ω) := by
    simp only [stochSum, tsub_zero, zero_add, one_smul, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : (k : ℝ≥0) * t / N = sj k := rfl
    have e2 : ((k : ℝ≥0) + 1) * t / N = sj (k + 1) := by simp [sj]
    rw [e1, e2, Matrix.smul_mul, Matrix.smul_mul]
  have hdefect (ω : Ω) : stochSum 0 (gramSym G)
      (fun u ω => (2 * β * Real.exp (-(κ * u))) • (Y u ω)ᵀ) Y 0 t N ω -
        (Real.exp (-(κ * t)) • ((Y t ω)ᵀ * Y t ω) - 1) = -Tn N ω := by
    rw [hsum]
    simp only [hTn, hW, hYj, hsjN]
    abel
  have hexp : ∀ n : ℕ, W (n + 1) * Real.exp (κ * δ) = W n := fun n => by
    simp only [hW, hsj n, NNReal.coe_add]
    rw [← Real.exp_add]
    congr 1
    ring
  have h𝓕 : ∀ j, Measurable[augmentedFiltration P G hG.measurable (sj j)] (Yj j) := fun j =>
    gram_adapted_version hG β hY (sj j)
  have hone : (fun ω => leftBrownian hG β 0 ω) =ᵐ[P] fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine (leftBrownian_spec hG β 0).1.ae_eq ?_
    refine ⟨fun i j => memLp_const _, fun i j => ?_⟩
    simp [eulerProduct_eq_eulerProd]
  have hT0 : Tn 0 =ᵐ[P] fun _ => 0 := by
    filter_upwards [hY.2.2 0, hone] with ω h1 h2
    have hY0 : Y 0 ω = 1 := h1.trans h2
    simp [hTn, hW, hYj, hsj0, hY0]
  have hstep : ∀ n < N, Tn (n + 1) =ᵐ[P] fun ω => Tn n ω + X n ω := by
    intro n _
    filter_upwards [hY.2.2 (sj n + δ), hY.2.2 (sj n), (leftBrownian_restart hG β δ (sj n)).1] with ω h1 h2 h3
    have hY1 : Yj (n + 1) ω = leftBrownian (hG.shift (sj n)) β δ ω * Yj n ω := by
      simp only [hYj, hsj n, h1, h3, h2]
    have hexp := hexp n
    have hBsym : β • (G (sj n + δ) ω - G (sj n) ω) + (β • (G (sj n + δ) ω - G (sj n) ω))ᵀ =
        (2 * β) • ΔS n ω := by
      simp only [hΔS, gramSym, hsj n, transpose_sub, transpose_smul, smul_sub, smul_add, smul_smul]
      module
    have key := gram_step_identity (Yj n ω) (leftBrownian (hG.shift (sj n)) β δ ω) (ΔS n ω)
      (W (n + 1)) (W n) (Real.exp (κ * δ)) (2 * β) hexp
    have hXeq : X n ω = (Yj n ω)ᵀ * (W (n + 1) • ((leftBrownian (hG.shift (sj n)) β δ ω)ᵀ *
        leftBrownian (hG.shift (sj n)) β δ ω - Real.exp (κ * δ) • (1 : Matrix (Fin d) (Fin d) ℝ)) -
        W n • ((2 * β) • ΔS n ω)) * Yj n ω := by
      simp only [hX, hR, gramRemainder, hBsym, hκdef]
    show Tn (n + 1) ω = Tn n ω + X n ω
    rw [hXeq, ← key]
    simp only [hTn, Finset.sum_range_succ, hY1]
    abel
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have htr : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => Mᵀ) :=
    continuous_id.matrix_transpose.measurable
  have hδT : δ ≤ T := hδt.trans ht
  have hRbound : ∀ n < N, energy P (R n) ≤ CR * (1 + K ^ 2 * T) * (δ : ℝ) ^ 2 := by
    intro n hn
    obtain ⟨-, -, hRE⟩ := HR (sj n) δ hδT (W (n + 1)) (W n)
    have hW1 : W (n + 1) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hκ (sj (n + 1)).coe_nonneg
      linarith)
    have hW1pos : 0 < W (n + 1) := Real.exp_pos _
    have he1 : 1 ≤ Real.exp (κ * δ) := Real.one_le_exp (mul_nonneg hκ δ.coe_nonneg)
    have hab : (W (n + 1) - W n) ^ 2 ≤ (K * δ) ^ 2 := by
      have h1 : W (n + 1) - W n = -(W (n + 1) * (Real.exp (κ * δ) - 1)) := by
        rw [← hexp n]; ring
      have h2 := gram_exp_sub_one_le hκ δ.coe_nonneg (NNReal.coe_le_coe.2 hδT)
      have h3 : W (n + 1) * (Real.exp (κ * δ) - 1) ≤ K * δ := by
        calc _ ≤ 1 * (Real.exp (κ * δ) - 1) := mul_le_mul_of_nonneg_right hW1 (by linarith)
          _ ≤ K * δ := by rw [one_mul, hK]; exact h2
      rw [h1, neg_sq]
      exact pow_le_pow_left₀ (mul_nonneg hW1pos.le (by linarith)) h3 2
    have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
    have hδT' : (δ : ℝ) ≤ T := NNReal.coe_le_coe.2 hδT
    refine hRE.trans ?_
    have h4 : W (n + 1) ^ 2 ≤ 1 := pow_le_one₀ hW1pos.le hW1
    have h5 : W (n + 1) ^ 2 * (δ : ℝ) ^ 2 ≤ (δ : ℝ) ^ 2 := by nlinarith [sq_nonneg (δ : ℝ)]
    have h6 : (W (n + 1) - W n) ^ 2 * (δ : ℝ) ≤ K ^ 2 * T * (δ : ℝ) ^ 2 := by
      calc _ ≤ (K * δ) ^ 2 * δ := mul_le_mul_of_nonneg_right hab hδ0
        _ = K ^ 2 * (δ : ℝ) ^ 2 * δ := by ring
        _ ≤ K ^ 2 * (δ : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hδT' (by positivity)
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h5 h6) hCR]
  have hXmem : ∀ n < N, (∀ i j, MemLp (fun ω => X n ω i j) 2 P) ∧
      energy P (X n) ≤ max M 0 * CR * (1 + K ^ 2 * T) * (δ : ℝ) ^ 2 := by
    intro n hn
    have hnT : sj n ≤ T := hsjle n hn.le
    obtain ⟨hR2, -, -⟩ := HR (sj n) δ hδT (W (n + 1)) (W n)
    have h𝒢 := (augmentedFiltration P G hG.measurable).le (sj n)
    have hAm : Measurable[augmentedFiltration P G hG.measurable (sj n)] fun ω => (Yj n ω)ᵀ :=
      htr.comp (h𝓕 n)
    have hD := measurable_gramRemainder hG β (sj n) δ (W (n + 1)) (W n)
    have hind := indep_gramRemainder hG β (sj n) δ (W (n + 1)) (W n)
    have hC4 := (hM4 (sj n) hnT).1
    have hA4 : Integrable (fun ω => frobNorm ((Yj n ω)ᵀ) ^ 4) P := by
      simpa only [gram_frobNorm_transpose] using hC4
    have hD2 : Integrable (fun ω => frobNorm (R n ω) ^ 2) P := integrable_sq_frobNorm hR2
    obtain ⟨hi, hI⟩ := gram_sandwich_energy_le h𝒢 hAm (h𝓕 n) hD hind hA4 hC4 hD2
    have hXm : Measurable (X n) :=
      gram_measurable_mul (gram_measurable_mul (htr.comp ((h𝓕 n).mono h𝒢 le_rfl))
        hD) ((h𝓕 n).mono h𝒢 le_rfl)
    refine ⟨gram_memLp_entries hXm hi, ?_⟩
    have hmax := (hM4 (sj n) hnT).2
    have hint4 : ∫ ω, frobNorm ((Yj n ω)ᵀ) ^ 4 ∂P ≤ max M 0 := by
      simpa only [gram_frobNorm_transpose] using hmax
    have hRn : 0 ≤ ∫ ω, frobNorm (R n ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    calc energy P (X n) ≤ ((∫ ω, frobNorm ((Yj n ω)ᵀ) ^ 4 ∂P + ∫ ω, frobNorm (Yj n ω) ^ 4 ∂P) / 2) *
          ∫ ω, frobNorm (R n ω) ^ 2 ∂P := hI
      _ ≤ max M 0 * energy P (R n) := by
          refine mul_le_mul ?_ le_rfl hRn (le_trans (integral_nonneg fun _ => by positivity) hmax)
          linarith
      _ ≤ max M 0 * (CR * (1 + K ^ 2 * T) * (δ : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hRbound n hn) (le_max_right _ _)
      _ = _ := by ring
  have horth : ∀ n < N, (∀ i j, MemLp (fun ω => Tn n ω i j) 2 P) →
      ∀ i j, ∫ ω, Tn n ω i j * X n ω i j ∂P = 0 := by
    intro n hn hZ2 i j
    have hnT : sj n ≤ T := hsjle n hn.le
    obtain ⟨hR2, hR0, -⟩ := HR (sj n) δ hδT (W (n + 1)) (W n)
    have h𝒢 := (augmentedFiltration P G hG.measurable).le (sj n)
    have hAm : Measurable[augmentedFiltration P G hG.measurable (sj n)] fun ω => (Yj n ω)ᵀ :=
      htr.comp (h𝓕 n)
    have hind := indep_gramRemainder hG β (sj n) δ (W (n + 1)) (W n)
    have hC4 := (hM4 (sj n) hnT).1
    have hA4 : Integrable (fun ω => frobNorm ((Yj n ω)ᵀ) ^ 4) P := by
      simpa only [gram_frobNorm_transpose] using hC4
    have hZm : Measurable[augmentedFiltration P G hG.measurable (sj n)] (Tn n) := by
      have hmono : ∀ {a b : ℝ≥0} {f : Ω → Matrix (Fin d) (Fin d) ℝ}, a ≤ b →
          Measurable[augmentedFiltration P G hG.measurable a] f →
          Measurable[augmentedFiltration P G hG.measurable b] f := fun hab hf =>
        hf.mono ((augmentedFiltration P G hG.measurable).mono hab) le_rfl
      have hsle : ∀ k ≤ n, sj k ≤ sj n := fun k hk => by
        simp only [sj]
        gcongr
      have hYk : ∀ k ≤ n, Measurable[augmentedFiltration P G hG.measurable (sj n)] (Yj k) :=
        fun k hk => hmono (hsle k hk) (h𝓕 k)
      have hS : ∀ k ≤ n, Measurable[augmentedFiltration P G hG.measurable (sj n)]
          (gramSym G (sj k)) := fun k hk => by
        have hg : Measurable[augmentedFiltration P G hG.measurable (sj n)] (G (sj k)) :=
          gram_measurable_augmented hG (hsle k hk)
        have : gramSym G (sj k) = fun ω => (1 / 2 : ℝ) • (G (sj k) ω + (G (sj k) ω)ᵀ) := rfl
        rw [this]
        exact (hg.add (htr.comp hg)).const_smul (1 / 2 : ℝ)
      have hsum' : Measurable[augmentedFiltration P G hG.measurable (sj n)] fun ω =>
          ∑ k ∈ Finset.range n, (2 * β * W k) • ((Yj k ω)ᵀ * ΔS k ω * Yj k ω) := by
        refine Finset.measurable_sum _ fun k hk => ?_
        have hk' : k < n := Finset.mem_range.1 hk
        have h1 := hYk k hk'.le
        have h2 : Measurable[augmentedFiltration P G hG.measurable (sj n)] (ΔS k) :=
          (hS (k + 1) hk').sub (hS k hk'.le)
        exact (gram_measurable_mul (gram_measurable_mul (htr.comp h1) h2) h1).const_smul
          (2 * β * W k)
      have hYn := hYk n le_rfl
      exact (((gram_measurable_mul (htr.comp hYn) hYn).const_smul (W n)).sub measurable_const).sub hsum'
    exact gram_sandwich_orth h𝒢 hZm hAm (h𝓕 n) hind hA4 hC4 hZ2 hR2 hR0 i j
  obtain ⟨hmem, henergy⟩ := gram_energy_sum_orth (fun n hn => (hXmem n hn).1) hT0 hstep horth
  have hneg : (fun ω => stochSum 0 (gramSym G)
        (fun u ω => (2 * β * Real.exp (-(κ * u))) • (Y u ω)ᵀ) Y 0 t N ω -
        (Real.exp (-(κ * t)) • ((Y t ω)ᵀ * Y t ω) - 1)) = fun ω => (-1 : ℝ) • Tn N ω := by
    funext ω
    rw [hdefect ω, neg_one_smul]
  refine ⟨fun i j => ?_, ?_⟩
  · refine (memLp_congr_ae (Filter.Eventually.of_forall fun ω => ?_)).2 ((hmem i j).const_mul (-1))
    · show _ = (-1 : ℝ) * Tn N ω i j
      rw [hdefect ω]
      simp
  · rw [hneg, gram_energy_smul, henergy]
    have hc : 0 ≤ max M 0 * CR * (1 + K ^ 2 * T) := by positivity
    have hsum := Finset.sum_le_card_nsmul (Finset.range N) (fun n => energy P (X n))
      (max M 0 * CR * (1 + K ^ 2 * T) * (δ : ℝ) ^ 2) fun n hn => (hXmem n (Finset.mem_range.1 hn)).2
    simp only [Finset.card_range, nsmul_eq_mul] at hsum
    have hδreal : (δ : ℝ) = t / N := by simp [hδdef]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have ht2 : (t : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 :=
      pow_le_pow_left₀ t.coe_nonneg (NNReal.coe_le_coe.2 ht) 2
    calc (-1 : ℝ) ^ 2 * ∑ n ∈ Finset.range N, energy P (X n)
        ≤ N * (max M 0 * CR * (1 + K ^ 2 * T) * (δ : ℝ) ^ 2) := by simpa using hsum
      _ = max M 0 * CR * (1 + K ^ 2 * T) * (t : ℝ) ^ 2 / N := by
          rw [hδreal]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 hc) hN'.le

end MatrixChaos
