module

public import AZCondensed.Prelim.Necas3.Pairing
public import AZCondensed.Prelim.Necas.SineBands
import AZCondensed.Prelim.Fractional.Interpolation
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInteriorDQ.HessianGradientH1
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport
import Homogenization.Sobolev.MatchedPair.Core
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Energy bounds for the Dirichlet spectral bands. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support (normalizedL2On)
open DivergenceFormProcess.Form
open scoped ENNReal InnerProductSpace Topology

namespace AZCondensed.Necas

open AZCondensed.Prelim

variable {d : ℕ}

theorem normalizedL2_gradient_eq {U : Set (Vec d)} (v : H1Function U) :
    normalizedL2On U (fun x ↦ euclideanNorm (v.grad x)) =
      Real.sqrt (volume U).toReal⁻¹ * ‖v.gradToHilbertVectorL2‖ := by
  unfold normalizedL2On volumeAverage
  simp_rw [euclideanNorm_sq]
  have h := inner_toHilbertVectorL2OfVecField_eq_integral v.grad_memVectorL2 v.grad_memVectorL2
  rw [real_inner_self_eq_norm_sq] at h
  change ‖v.gradToHilbertVectorL2‖ ^ 2 = ∫ x in U, vecNormSq (v.grad x) at h
  rw [← h, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

theorem normalizedL2_value_eq {U : Set (Vec d)} (v : H1Function U) :
    normalizedL2On U v.toFun = Real.sqrt (volume U).toReal⁻¹ * ‖v.toScalarL2‖ := by
  unfold normalizedL2On volumeAverage
  have h : ‖v.toScalarL2‖ ^ 2 = ∫ x in U, v.toFun x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [H1Function.toScalarL2, Homogenization.toScalarL2, inner_toLp_eq_integral_mul, pow_two]
  rw [← h, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- Applying the fractional interpolation bound to the gradient of an H² function. -/
theorem exists_fracFullNorm_gradient_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (j L k : ℤ), j ≤ L → L ≤ k →
      ∀ (v : H1Function (cube z k)) (H : HasWeakHessianOn (cube z k) v),
      Integrable (fun x ↦ matrixOperatorNorm (fun i l ↦ H.hess i l x) ^ 2)
        (volume.restrict (cube z k)) →
      fracFullNorm L (cube z k) v.grad ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (((L : ℝ) - j) / 4) *
          Real.sqrt (volume (cube z k)).toReal⁻¹ *
          (‖v.gradToHilbertVectorL2‖ + (3 : ℝ) ^ j *
            Real.sqrt (∫ x in cube z k, matrixOperatorNorm (fun i l ↦ H.hess i l x) ^ 2))) := by
  obtain ⟨C, hC, hc⟩ := fracFullNorm_le_h1 d
  refine ⟨C * (1 + d), by positivity, ?_⟩
  intro z j L k hj hk v H hI
  have h := hc z j L k hj hk H.gradCoordH1Function
  simp only [HasWeakHessianOn.gradCoordH1Function_apply,
    HasWeakHessianOn.gradCoordH1Function_grad] at h
  change fracFullNorm L (cube z k) v.grad ≤ _ at h
  rw [normalizedL2_gradient_eq] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  let U := cube z k
  let c := Real.sqrt (volume U).toReal⁻¹
  let M := fun x ↦ matrixOperatorNorm (fun i l ↦ H.hess i l x)
  let A := fun x ↦ matrixFrobeniusMagnitude (fun i l ↦ H.hess i l x)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hA : normalizedL2On U A ≤ c * (d : ℝ) * Real.sqrt (∫ x in U, M x ^ 2) := by
    unfold normalizedL2On volumeAverage
    rw [Real.sqrt_mul (by positivity)]
    change c * _ ≤ c * _ * _
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    have hpt : ∀ x, A x ^ 2 ≤ (d : ℝ)^2 * M x ^ 2 := by
      intro x
      rw [← mul_pow]
      exact pow_le_pow_left₀ (matrixFrobeniusMagnitude_nonneg _)
        (matrixFrobeniusNorm_le_dim_mul_matrixOperatorNorm _) 2
    have hi := integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ sq_nonneg (A x))
      (hI.const_mul ((d : ℝ)^2)) (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul] at hi
    calc
      _ ≤ Real.sqrt ((d : ℝ)^2 * ∫ x in U, M x ^ 2) := Real.sqrt_le_sqrt hi
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  change _ * _ * (c * ‖v.gradToHilbertVectorL2‖ + (3 : ℝ)^j * normalizedL2On U A) ≤
    _ * _ * c * (‖v.gradToHilbertVectorL2‖ + (3 : ℝ)^j * Real.sqrt (∫ x in U, M x ^ 2))
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (by positivity)))
    (by positivity) |>.trans ?_
  have hnonneg : 0 ≤ C * (3 : ℝ) ^ (((L : ℝ) - j) / 4) * c * ‖v.gradToHilbertVectorL2‖ * d := by positivity
  have hnonneg' : 0 ≤ C * (3 : ℝ) ^ (((L : ℝ) - j) / 4) * c * (3 : ℝ)^j * Real.sqrt (∫ x in U, M x ^ 2) := by positivity
  nlinarith only [hnonneg, hnonneg']

private theorem gradient_inner_sineGraphMode {a : Vec d} {T : ℝ} (hT : 0 < T)
    (m n : Fin d → ℕ) (hne : m ≠ n) :
    ⟪ZeroTraceSobolev.gradient (sineGraphMode (a := a) hT m),
      ZeroTraceSobolev.gradient (sineGraphMode (a := a) hT n)⟫_ℝ = 0 := by
  rw [sineGraphMode, sineGraphMode]
  simp only [ZeroTraceSobolev.gradient_ofH10Function, H1Function.gradToHilbertVectorL2,
    inner_toHilbertVectorL2OfVecField_eq_integral, sineH10_grad, vecDot]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    simp_rw [show ∀ x, (sineFreq T m i * sineMode a T (Pi.single i 1) m x) *
        (sineFreq T n i * sineMode a T (Pi.single i 1) n x) =
        (sineFreq T m i * sineFreq T n i) *
        (sineMode a T (Pi.single i 1) m x * sineMode a T (Pi.single i 1) n x) by intro; ring,
      integral_const_mul, integral_sineMode_mul_sineMode a T hT _ m n, ite_eq_right hne, mul_zero]
  · intro i _
    exact ((memLp_sineMode a T (Pi.single i 1) m).const_mul _).integrable_mul
      ((memLp_sineMode a T (Pi.single i 1) n).const_mul _)

private theorem eq_graph_of_toFun_eq {U : Set (Vec d)} (hU : IsOpen U)
    (u v : H10Function U) (h : u.toFun = v.toFun) :
    ZeroTraceSobolev.ofH10Function u = ZeroTraceSobolev.ofH10Function v := by
  apply ZeroTraceSobolev.ext
  · exact Homogenization.toScalarL2_congr h
  · have hg := Homogenization.Book.Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hU (Filter.Eventually.of_forall (congrFun h))
    simp only [ZeroTraceSobolev.gradient_ofH10Function, H1Function.gradToHilbertVectorL2,
      toHilbertVectorL2OfVecField, toHilbertVectorL2]
    apply MemLp.toLp_congr
    exact hg.mono (fun x hx ↦ congrArg HilbertVec.ofVec hx)

private theorem band_grad_pair {a : Vec d} {T : ℝ} (hT : 0 < T) (L : ℤ)
    (V : {j : ℤ // j ≤ L} → H10Function (axisCube a T))
    (hV : ∀ j : {j : ℤ // j ≤ L}, ∃ (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ),
      (∀ m ∈ S, √(sineLambda T m) ≤ (3 : ℝ) ^ (-j.1) ∧
        (j.1 < L → (3 : ℝ) ^ (-j.1 - 1) < √(sineLambda T m))) ∧
        (V j).toFun = (fun x ↦ ∑ m ∈ S, c m * sineMode a T 0 m x))
    (j j' : {j : ℤ // j ≤ L}) (hne : j ≠ j') :
    ⟪(V j).toH1Function.gradToHilbertVectorL2, (V j').toH1Function.gradToHilbertVectorL2⟫_ℝ = 0 := by
  classical
  obtain ⟨S, c, hS, hf⟩ := hV j
  obtain ⟨S', c', hS', hf'⟩ := hV j'
  obtain ⟨w, H, hΔ, hw, hwf, _⟩ := exists_sineCombination_parseval (a := a) hT S c
  obtain ⟨w', H', hΔ', hw', hwf', _⟩ := exists_sineCombination_parseval (a := a) hT S' c'
  have he := eq_graph_of_toFun_eq (isOpen_axisCube a T) (V j) w (hf.trans hwf.symm)
  have he' := eq_graph_of_toFun_eq (isOpen_axisCube a T) (V j') w' (hf'.trans hwf'.symm)
  rw [hw] at he
  rw [hw'] at he'
  change ⟪ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function (V j)),
    ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function (V j'))⟫_ℝ = _
  rw [he, he']
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmn : m ≠ n := by
    intro h
    subst n
    have hjne : j.1 ≠ j'.1 := fun hh ↦ hne (Subtype.ext hh)
    rcases lt_or_gt_of_ne hjne with hlt | hlt
    · have h₁ := (hS' m hn).1
      have h₂ := (hS m hm).2 (hlt.trans_le j'.2)
      exact (not_lt_of_ge (zpow_le_zpow_right₀ (by norm_num) (by omega))).elim (h₂.trans_le h₁)
    · have h₁ := (hS m hm).1
      have h₂ := (hS' m hn).2 (hlt.trans_le j.2)
      exact (not_lt_of_ge (zpow_le_zpow_right₀ (by norm_num) (by omega))).elim (h₂.trans_le h₁)
  rw [gradient_inner_sineGraphMode hT m n hmn, mul_zero, mul_zero]

private theorem band_pairing_eq (z : Vec d) (k L : ℤ)
    (v : H10Function (cube z k)) (V : {j : ℤ // j ≤ L} → H10Function (cube z k))
    (hV : HasSum (fun j ↦ ZeroTraceSobolev.ofH10Function (V j)) (ZeroTraceSobolev.ofH10Function v))
    (hS : ∀ j : {j : ℤ // j ≤ L}, ∃ (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ),
      (∀ m ∈ S, √(sineLambda ((3 : ℝ)^k) m) ≤ (3 : ℝ) ^ (-j.1) ∧
        (j.1 < L → (3 : ℝ) ^ (-j.1 - 1) < √(sineLambda ((3 : ℝ)^k) m))) ∧
        (V j).toFun = (fun x ↦ ∑ m ∈ S, c m * sineMode (fun i ↦ z i - (3 : ℝ)^k / 2)
          ((3 : ℝ)^k) 0 m x))
    (j : {j : ℤ // j ≤ L}) :
    volumeAverage (cube z k) (fun x ↦ vecDot (v.grad x) ((V j).grad x)) =
      normalizedL2On (cube z k) (fun x ↦ euclideanNorm ((V j).grad x)) ^ 2 := by
  classical
  have hb : ∀ i, i ≠ j →
      ⟪(V j).gradToHilbertVectorL2, (V i).gradToHilbertVectorL2⟫_ℝ = 0 := by
    revert v V
    rw [cube_eq_axisCube]
    intro v V _ hS i hi
    exact band_grad_pair (by positivity) L V hS j i hi.symm
  have hsum := hV.mapL ZeroTraceSobolev.gradient
  simp only [ZeroTraceSobolev.gradient_ofH10Function] at hsum
  have hs := hsum.mapL (innerSL ℝ (V j).toH1Function.gradToHilbertVectorL2)
  change HasSum (fun i ↦ ⟪(V j).gradToHilbertVectorL2, (V i).gradToHilbertVectorL2⟫_ℝ)
    ⟪(V j).gradToHilbertVectorL2, v.gradToHilbertVectorL2⟫_ℝ at hs
  have he := hs.unique (hasSum_single j hb)
  rw [real_inner_self_eq_norm_sq, real_inner_comm,
    H1Function.gradToHilbertVectorL2, H1Function.gradToHilbertVectorL2,
    inner_toHilbertVectorL2OfVecField_eq_integral] at he
  rw [normalizedL2_gradient_eq, mul_pow, Real.sq_sqrt (by positivity), volumeAverage, he]
  rfl

/-- Equation (3.13). The sine-band decomposition of the Poisson solution has the normalized gradient
energy bound at every band. -/
theorem exists_poisson_sine_band_energy (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (F : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ∃ V : {j : ℤ // j ≤ L} → H10Function (cube z k),
          HasSum (fun j ↦ ZeroTraceSobolev.ofH10Function (V j)) (ZeroTraceSobolev.ofH10Function v) ∧
          ∀ j : {j : ℤ // j ≤ L},
            (∃ (S : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℝ),
              (∀ m ∈ S, √(sineLambda ((3 : ℝ)^k) m) ≤ (3 : ℝ) ^ (-j.1) ∧
                (j.1 < L → (3 : ℝ) ^ (-j.1 - 1) < √(sineLambda ((3 : ℝ)^k) m))) ∧
                (V j).toFun = (fun x ↦ ∑ m ∈ S, c m * sineMode (fun i ↦ z i - (3 : ℝ)^k / 2)
                  ((3 : ℝ)^k) 0 m x)) ∧
            (j.1 < L → ‖(V j).toH1Function.toScalarL2‖ ≤ (3 : ℝ) ^ (j.1 + 1) *
              ‖(V j).toH1Function.gradToHilbertVectorL2‖) ∧
            let G := normalizedL2On (cube z k) (fun x ↦ euclideanNorm ((V j).grad x))
            G ^ 2 = volumeAverage (cube z k) (fun x ↦ vecDot (v.grad x) ((V j).grad x)) ∧
            ENNReal.ofReal (G ^ 2) ≤ ENNReal.ofReal (C * (3 : ℝ)^(((L : ℝ) - j.1) / 4) * G) *
              poissonBesovBudget z k L F := by
  classical
  obtain ⟨C, hC, hc⟩ := exists_abs_poisson_pairing_le d
  obtain ⟨D, hD, hd⟩ := exists_fracFullNorm_gradient_le d
  refine ⟨2 * C * D, by positivity, ?_⟩
  intro z k L hL F v hF hv
  obtain ⟨V, hsum, hV⟩ := exists_dirichlet_sine_band_decomposition z k L hL
    (ZeroTraceSobolev.ofH10Function v)
  choose S c W H hΔ hfreq hf hW hI hH hB hval hmean using hV
  have hs : HasSum (fun j ↦ ZeroTraceSobolev.ofH10Function (W j)) (ZeroTraceSobolev.ofH10Function v) := by
    simpa only [hW] using hsum
  refine ⟨W, hs, fun j ↦ ⟨⟨S j, c j, hfreq j, hf j⟩, hval j, ?_⟩⟩
  let G := normalizedL2On (cube z k) (fun x ↦ euclideanNorm ((W j).grad x))
  have hg : 0 ≤ G := Real.sqrt_nonneg _
  have he := band_pairing_eq z k L v W hs (fun j ↦ ⟨S j, c j, hfreq j, hf j⟩) j
  change G ^ 2 = _ ∧ _ 
  refine ⟨he.symm, ?_⟩
  have hfrac := hd z j.1 L k j.2 hL (W j).toH1Function (H j) (hI j)
  have hB' := (hH j).trans (hB j)
  have hpow : (3 : ℝ)^j.1 * (3 : ℝ)^(-j.1) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have hsumle : ‖(W j).gradToHilbertVectorL2‖ + (3 : ℝ)^j.1 *
      Real.sqrt (∫ x in cube z k, matrixOperatorNorm (fun i l ↦ (H j).hess i l x) ^ 2) ≤
      2 * ‖(W j).gradToHilbertVectorL2‖ := by
    have hh := mul_le_mul_of_nonneg_left hB' (by positivity : 0 ≤ (3 : ℝ)^j.1)
    rw [← mul_assoc, hpow, one_mul] at hh
    linarith only [hh]
  have hfrac' : fracFullNorm L (cube z k) (W j).grad ≤
      ENNReal.ofReal (2 * D * (3 : ℝ)^(((L : ℝ) - j.1) / 4) * G) := by
    refine hfrac.trans (ENNReal.ofReal_le_ofReal ?_)
    change _ ≤ 2 * D * (3 : ℝ)^(((L : ℝ) - j.1) / 4) *
      normalizedL2On (cube z k) (fun x ↦ euclideanNorm ((W j).grad x))
    rw [normalizedL2_gradient_eq]
    exact (mul_le_mul_of_nonneg_left hsumle (by positivity)).trans_eq (by ring)
  have hfin : fracSeminorm (1 / 4) (cube z k) (W j).grad ≠ ∞ := by
    intro ht
    unfold fracFullNorm at hfrac'
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', add_top] at hfrac'
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hfrac')
  have hp := hc z k L hL F (W j).grad v hF (W j).toH1Function.grad_memVectorL2 hfin hv
  rw [he, abs_of_nonneg (sq_nonneg _), hmean j] at hp
  simp only [sub_zero] at hp
  refine hp.trans (mul_le_mul' (mul_le_mul' le_rfl hfrac') le_rfl) |>.trans_eq ?_
  rw [← ENNReal.ofReal_mul hC.le]
  congr 2
  ring

end AZCondensed.Necas
