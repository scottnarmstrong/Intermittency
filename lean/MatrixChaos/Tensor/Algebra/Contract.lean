module

public import MatrixChaos.Frozen.Defs.isoTensor
public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Frozen.Defs.tensorH

/-! # Contractions of the isotropic tensors

The four index contractions of `𝖢(σ_S², σ_Ω²)` (`sections/01-statements.tex:17-59`): two vanish or
give `h(𝖢)`, two give `c(𝖢)`. These are the algebra behind Lemma 2.2(ii) and (iii). -/

public section

namespace MatrixChaos.Tensor

variable {d : ℕ}

private lemma cast_sub_one_ne_zero (hd : 2 ≤ d) : (d : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  intro h
  linarith

/-- Contraction of the first pair of indices: `∑_i 𝖢_iikl = 0`. -/
theorem sum_isoTensor_iikl (hd : 2 ≤ d) (σS2 σΩ2 : ℝ) (k l : Fin d) :
    ∑ i, isoTensor d σS2 σΩ2 i i k l = 0 := by
  have h0 : (d : ℝ) ≠ 0 := by positivity
  simp [isoTensor, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rcases eq_or_ne k l with rfl | h
  · simp
    field_simp
    ring
  · simp [h, h.symm]

/-- Contraction of the two middle indices: `∑_j 𝖢_ijjl = h(𝖢) δ_il`. -/
theorem sum_isoTensor_ijjl (hd : 2 ≤ d) (σS2 σΩ2 : ℝ) (i l : Fin d) :
    ∑ j, isoTensor d σS2 σΩ2 i j j l = tensorH σS2 σΩ2 * (if i = l then 1 else 0) := by
  have h0 : (d : ℝ) ≠ 0 := by positivity
  have h1 := cast_sub_one_ne_zero hd
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  simp [isoTensor, lambdaS, lambdaOmega, tensorH, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rcases eq_or_ne i l with rfl | h
  · simp
    field_simp
    ring
  · simp [h]

/-- Contraction of the first and third indices: `∑_i 𝖢_ijil = c(𝖢) δ_jl`. -/
theorem sum_isoTensor_ijil (hd : 2 ≤ d) (σS2 σΩ2 : ℝ) (j l : Fin d) :
    ∑ i, isoTensor d σS2 σΩ2 i j i l = tensorC σS2 σΩ2 * (if j = l then 1 else 0) := by
  have h0 : (d : ℝ) ≠ 0 := by positivity
  have h1 := cast_sub_one_ne_zero hd
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  simp [isoTensor, lambdaS, lambdaOmega, tensorC, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rcases eq_or_ne j l with rfl | h
  · simp
    field_simp
    ring
  · simp [h, h.symm]

/-- Contraction of the second and fourth indices: `∑_j 𝖢_ijkj = c(𝖢) δ_ik`. -/
theorem sum_isoTensor_ijkj (hd : 2 ≤ d) (σS2 σΩ2 : ℝ) (i k : Fin d) :
    ∑ j, isoTensor d σS2 σΩ2 i j k j = tensorC σS2 σΩ2 * (if i = k then 1 else 0) := by
  have h0 : (d : ℝ) ≠ 0 := by positivity
  have h1 := cast_sub_one_ne_zero hd
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  simp [isoTensor, lambdaS, lambdaOmega, tensorC, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rcases eq_or_ne i k with rfl | h
  · simp
    field_simp
    ring
  · simp [h]

end MatrixChaos.Tensor
