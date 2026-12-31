module

public import MatrixChaos.Lengths.GramSde.Law.Hyp.Incr
public import MatrixChaos.Lengths.GramSde.Law.Comp.Mean
public import MatrixChaos.Frozen.Defs.meshMean
import MatrixChaos.Brownian.Mesh.Normalization
import MatrixChaos.Lengths.GramSde.Stilde.Close
import MatrixChaos.Frozen.leftBrownian_spec

/-! # The difference `R - R^E` of the true and comparator increments

`sections/06-pf-brownian.tex:47`. With `a = e^{-κδ}`, `B + Bᵗ = 2β ΔS`, the difference of `R = a Oᵗ ΞᵗΞ O` and
`R^E = Oᵗ T(ΔS) O` is `Oᵗ W O` with `W = gramRemainder a a - K - (1 - a)(B + Bᵗ)`, `K = T(ΔS) - 1 - 2βΔS` the
normalized-exponential correction. Both `gramRemainder a a` (`Eq/StepR`) and `K`
(`Brownian/Mesh/Normalization`) have energy `O(δ²)`, so `E|R - R^E|² ≤ Cδ²`, which is `o(δ)`; `R - R^E` is
centred and in `L²`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter NormedSpace
open MatrixChaos.EulerL2
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem gramDS_eq_sub (s δ : ℝ≥0) (ω : Ω) :
    gramDS G s δ ω = gramSym G (s + δ) ω - gramSym G s ω := by
  simp only [gramDS, gramSym, transpose_sub, smul_add, smul_sub]
  abel

theorem gramDS_add_transpose (β : ℝ) (s δ : ℝ≥0) (ω : Ω) :
    β • (G (s + δ) ω - G s ω) + (β • (G (s + δ) ω - G s ω))ᵀ = (2 * β) • gramDS G s δ ω := by
  simp only [gramDS, gramSym, transpose_smul, smul_add, smul_smul, transpose_sub]
  rw [show 2 * β * (1 / 2) = β by ring]

omit [IsProbabilityMeasure P] in
/-- `φ = (1/d) E tr exp(2βΔS)` is the mesh mean of the symmetrized driver. -/
theorem gramPhi_eq_meshMean (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) (N : ℕ) :
    gramPhi β P (gramDS G 0 (T / N)) = meshMean P (gramSym G) (2 * β) T N := by
  unfold gramPhi meshMean
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hG.zero] with ω h0
  simp [gramDS, gramSym, h0]

/-- **The `q`-bound.**  For the mesh `δ = T/N`, `N` large, `R - R^E` is in `L²`, centred, measurable and
has energy at most `C δ²`, uniformly in the start `s`.  Here `R^E` is normalized by
`φ = (1/d) E tr exp(2βΔS)`. -/
theorem exists_energy_gramIncr_sub_comp_le (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s : ℝ≥0,
      Measurable (fun ω => gramIncr hG β s (T / N) ω -
        gramCompIncr hG β (gramPhi β P (gramDS G 0 (T / N))) s (T / N) ω) ∧
      (∀ i j, MemLp (fun ω => (gramIncr hG β s (T / N) ω -
        gramCompIncr hG β (gramPhi β P (gramDS G 0 (T / N))) s (T / N) ω) i j) 2 P) ∧
      (∀ i j, ∫ ω, (gramIncr hG β s (T / N) ω -
        gramCompIncr hG β (gramPhi β P (gramDS G 0 (T / N))) s (T / N) ω) i j ∂P = 0) ∧
      energy P (fun ω => gramIncr hG β s (T / N) ω -
        gramCompIncr hG β (gramPhi β P (gramDS G 0 (T / N))) s (T / N) ω) ≤
          C * ((T / N : ℝ≥0) : ℝ) ^ 2 := by
  have hκ : 0 ≤ tensorC σS2 σΩ2 * β ^ 2 := mul_nonneg (add_nonneg hS hΩ) (sq_nonneg _)
  obtain ⟨C₁, hC₁, H₁⟩ := gram_remainder_energy hd hS hΩ hne hG β T
  obtain ⟨C₂, hC₂, H₂⟩ := gram_step_energy β hκ hG T
  obtain ⟨C₃, H₃⟩ := Brownian.Mesh.exists_meshExpCorrection hd (isSlBrownian_gramSym hG) (2 * β) T
  obtain ⟨Cp, hCp, Hp⟩ := exists_energy_gramIncr_sub_one_le hd hS hΩ hne hG β T
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  set κ : ℝ := tensorC σS2 σΩ2 * β ^ 2 with hκdef
  refine ⟨2 * (C₁ + 2 * (max C₃ 0 + 4 * κ ^ 2 * C₂ * T)), by positivity, ?_⟩
  filter_upwards [H₃, eventually_gt_atTop 0] with N hN hN0 s
  obtain ⟨-, HK⟩ := hN
  set δ : ℝ≥0 := T / N with hδdef
  have hδT : δ ≤ T := div_le_self zero_le (by exact_mod_cast hN0)
  have hδ0 : (0 : ℝ) ≤ δ := δ.coe_nonneg
  set φ : ℝ := gramPhi β P (gramDS G 0 δ) with hφdef
  have hφ : φ = meshMean P (gramSym G) (2 * β) T N := gramPhi_eq_meshMean hG β T N
  obtain ⟨hK2, hK0, hKE⟩ := HK (a := s) (b := s + δ) le_self_add (by simp [hδdef])
  set a : ℝ := Real.exp (-(κ * δ)) with ha
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hδ0])
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  set B : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => β • (G (s + δ) ω - G s ω) with hB
  have hBm : Measurable B := ((hG.measurable _).sub (hG.measurable s)).const_smul β
  have hSm : Measurable fun ω => B ω + (B ω)ᵀ := hBm.add (gram_measurable_transpose hBm)
  obtain ⟨hR2, -, hRE⟩ := H₁ s δ hδT a a
  obtain ⟨-, -, hB2, hBE⟩ := H₂ s δ hδT
  have hBT2 : ∀ i j, MemLp (fun ω => (B ω)ᵀ i j) 2 P := fun i j => hB2 j i
  have hS2 : ∀ i j, MemLp (fun ω => (B ω + (B ω)ᵀ) i j) 2 P := fun i j => (hB2 i j).add (hBT2 i j)
  -- the correction `K' = T(ΔS) - 1 - (B + Bᵗ)`
  let K' : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => gramT β φ (gramDS G s δ ω) - 1 - (B ω + (B ω)ᵀ)
  have hKK (ω : Ω) : K' ω = Brownian.Mesh.meshExpCorrection (meshMean P (gramSym G) (2 * β) T N)
      ((2 * β) • (gramSym G (s + δ) ω - gramSym G s ω)) := by
    rw [← gramDS_eq_sub, ← hφ]
    simp only [K', hB, gramDS_add_transpose, gramT, Brownian.Mesh.meshExpCorrection]
  have hK2' : ∀ i j, MemLp (fun ω => K' ω i j) 2 P := by simpa only [hKK] using hK2
  have hKE' : energy P K' ≤ C₃ * (δ : ℝ) ^ 2 := by
    have := hKE
    simp only [← hKK, NNReal.coe_add, add_sub_cancel_left] at this
    exact this
  have hO := fun ω => gramFrameAt_mem hG β s ω
  have hCm1 (ω : Ω) : gramCompIncr hG β φ s δ ω - 1 = (gramFrameAt hG β s ω)ᵀ *
      (gramT β φ (gramDS G s δ ω) - 1) * gramFrameAt hG β s ω := by
    have ho' := (mem_orthogonalGroup_iff' (Fin d) ℝ).1 (hO ω)
    simp only [gramCompIncr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ho']
  let W : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => gramRemainder hG β s δ a a ω +
    (-1 : ℝ) • (K' ω + (1 - a) • (B ω + (B ω)ᵀ))
  have hW (ω : Ω) : gramIncr hG β s δ ω - gramCompIncr hG β φ s δ ω =
      (gramFrameAt hG β s ω)ᵀ * W ω * gramFrameAt hG β s ω := by
    have e : gramIncr hG β s δ ω - gramCompIncr hG β φ s δ ω =
        (gramIncr hG β s δ ω - 1) - (gramCompIncr hG β φ s δ ω - 1) := by abel
    rw [e, gramIncr_sub_one_eq, hCm1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    rw [gram_incr_V_eq hG β s δ ω]
    simp only [W, K', hB, ha, hκdef]
    module
  have hKm : Measurable K' :=
    (((measurable_gramT β φ).comp (measurable_gramDS (hG.measurable _) (hG.measurable _))).sub_const
      1).sub hSm
  have hWm : Measurable W :=
    (measurable_gramRemainder hG β s δ a a).add ((hKm.add (hSm.const_smul (1 - a))).const_smul (-1 : ℝ))
  have hE1 : ∀ i j, MemLp (fun ω => (K' ω + (1 - a) • (B ω + (B ω)ᵀ)) i j) 2 P := fun i j =>
    (hK2' i j).add ((hS2 i j).const_mul (1 - a))
  have hW2 : ∀ i j, MemLp (fun ω => W ω i j) 2 P := fun i j => by
    have h := (hR2 i j).add ((hE1 i j).const_mul (-1))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    exact h
  obtain ⟨hc2, hcE⟩ := gram_conj_frame (P := P) hO (measurable_gramFrameAt hG β s) hWm hW2
  have hcent : ∀ i j, ∫ ω, (gramIncr hG β s δ ω - gramCompIncr hG β φ s δ ω) i j ∂P = 0 := by
    intro i j
    have hi1 : Integrable (fun ω => (gramIncr hG β s δ ω - 1) i j) P :=
      ((Hp s δ hδT).1 i j).integrable one_le_two
    have hi2 : Integrable (fun ω => (gramCompIncr hG β φ s δ ω - 1) i j) P :=
      (memLp_gramCompIncr_sub_one hd hG β φ s δ i j).integrable one_le_two
    have h1 := integral_gramIncr_sub_one hd hS hΩ hne hG β s δ i j
    have h2 := integral_gramCompIncr_sub_one hd hG β s δ i j
    calc ∫ ω, (gramIncr hG β s δ ω - gramCompIncr hG β φ s δ ω) i j ∂P
        = ∫ ω, ((gramIncr hG β s δ ω - 1) i j - (gramCompIncr hG β φ s δ ω - 1) i j) ∂P := by
          congr 1; funext ω; simp only [Matrix.sub_apply]; ring
      _ = 0 := by rw [integral_sub hi1 hi2, h1, h2, sub_zero]
  -- the energy bound
  have hBE' : energy P B ≤ C₂ * δ := hBE
  have hBT : energy P (fun ω => (B ω)ᵀ) = energy P B := by
    simp only [energy, gram_frobNorm_transpose]
  have hSE : energy P (fun ω => B ω + (B ω)ᵀ) ≤ 4 * (C₂ * δ) := by
    have := energy_add_le hB2 hBT2
    rw [hBT] at this
    change energy P (fun ω => B ω + (B ω)ᵀ) ≤ 2 * (energy P B + energy P B) at this
    linarith
  have hE1E : energy P (fun ω => K' ω + (1 - a) • (B ω + (B ω)ᵀ)) ≤
      2 * (energy P K' + (1 - a) ^ 2 * energy P (fun ω => B ω + (B ω)ᵀ)) := by
    have := energy_add_le hK2' (Y := fun ω => (1 - a) • (B ω + (B ω)ᵀ))
      (fun i j => (hS2 i j).const_mul (1 - a))
    rwa [gram_energy_smul] at this
  have hWE : energy P W ≤ 2 * (energy P (gramRemainder hG β s δ a a) +
      energy P (fun ω => K' ω + (1 - a) • (B ω + (B ω)ᵀ))) := by
    have := energy_add_le hR2 (Y := fun ω => (-1 : ℝ) • (K' ω + (1 - a) • (B ω + (B ω)ᵀ)))
      (fun i j => (hE1 i j).const_mul (-1))
    rwa [gram_energy_smul, neg_one_sq, one_mul] at this
  have hx : (0 : ℝ) ≤ 1 - a := sub_nonneg.2 ha1
  have hxk : 1 - a ≤ κ * δ := by linarith [Real.add_one_le_exp (-(κ * δ))]
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
  have hRE' : energy P (gramRemainder hG β s δ a a) ≤ C₁ * (δ : ℝ) ^ 2 := by
    have : C₁ * (a ^ 2 * (δ : ℝ) ^ 2 + (a - a) ^ 2 * δ) ≤ C₁ * (δ : ℝ) ^ 2 := by
      rw [sub_self]
      nlinarith [mul_le_mul_of_nonneg_right ha2 (sq_nonneg (δ : ℝ))]
    exact hRE.trans this
  have hKE'' : energy P K' ≤ max C₃ 0 * (δ : ℝ) ^ 2 :=
    hKE'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hSE0 := energy_nonneg (P := P) (fun ω => B ω + (B ω)ᵀ)
  have hδ2 : (δ : ℝ) ^ 2 ≤ T * δ := by
    have : (δ : ℝ) ≤ T := hδT
    nlinarith
  have hD : (1 - a) ^ 2 * energy P (fun ω => B ω + (B ω)ᵀ) ≤ 4 * κ ^ 2 * C₂ * T * (δ : ℝ) ^ 2 := by
    calc (1 - a) ^ 2 * energy P (fun ω => B ω + (B ω)ᵀ) ≤ (κ * δ) ^ 2 * (4 * (C₂ * δ)) :=
          mul_le_mul (pow_le_pow_left₀ hx hxk 2) hSE hSE0 (sq_nonneg _)
      _ = 4 * κ ^ 2 * C₂ * (δ : ℝ) ^ 2 * δ := by ring
      _ ≤ 4 * κ ^ 2 * C₂ * T * (δ : ℝ) ^ 2 := by
          have : 0 ≤ 4 * κ ^ 2 * C₂ := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hδ2 this]
  refine ⟨?_, ?_, hcent, ?_⟩
  · simp_rw [hW]
    exact gram_measurable_mul (gram_measurable_mul (gram_measurable_transpose
      (measurable_gramFrameAt hG β s)) hWm) (measurable_gramFrameAt hG β s)
  · simpa only [hW] using hc2
  · simp_rw [hW]
    refine hcE.le.trans (hWE.trans ?_)
    linarith only [hE1E, hRE', hKE'', hD]

end MatrixChaos
