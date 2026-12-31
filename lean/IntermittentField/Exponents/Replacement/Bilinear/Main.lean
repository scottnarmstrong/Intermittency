module

public import IntermittentField.Exponents.Replacement.Bilinear.Cube
public import IntermittentField.Exponents.Replacement.Bilinear.Decomp
public import IntermittentField.Exponents.Replacement.Cover.Chain
import IntermittentField.Exponents.Replacement.Bilinear.Arith
import IntermittentField.Exponents.Replacement.Bilinear.Glue
import IntermittentField.Exponents.Replacement.Bilinear.Sum
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Model.Core.Facts

/-!
# The bilinear estimate of Lemma 8.3 (e.ex.bilinear)

Step 1 of the proof of Lemma 8.3 (`sections/08-exponents.tex:105–130`), with `H = 0` (the case `H ≠ 0` is
`exrepl_energy_of_bilinear`) and `d ≥ 2` (chains of cubes of `𝒯`).
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The bilinear estimate (e.ex.bilinear), 08:119–130. -/
theorem exrepl_bilinear (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Vec d) (i : ℤ) (ν : ℝ) (a : CoeffField d) (σ Z : ℝ), 0 < ν →
      0 < σ → IsUniformlyElliptic (exreplAnnulus x₀ i) a →
      (∀ᵐ p ∂volume.restrict (exreplAnnulus x₀ i), symmPart (a p) = ν • (1 : Mat d)) →
      (∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre x₀ i k) (i - 2) a σ ≤ Z) →
      ∀ f g : H1Function (exreplAnnulus x₀ i),
        IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) f 0 →
        IsDivFormWeakSolutionOn a (exreplAnnulus x₀ i) g 0 →
        ∃ c : ℝ, |∫ p in exreplAnnulus x₀ i, vecDot (exreplGrad (exreplCutoff x₀ i) p)
            (matVecMul (a p) (f.grad p)) * (g p - c)| ≤
          C * Z ^ 2 * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (f.grad p)) *
            √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p))) := by
  obtain ⟨Cs, hCs0, Hs⟩ := exrepl_cutoff_split d
  obtain ⟨Cc, hCc, Hc⟩ := exrepl_bil_cube d
  obtain ⟨Co, hCo, Ho⟩ := exrepl_bil_osc d
  set N : ℝ := ((exreplIdxFin d).card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨2 * (Cc * Cs * (1 / 9 + Co)) * N * 3 ^ d + 1, by positivity, ?_⟩
  intro x₀ i ν a σ Z hν hσ ha hs hZ f g hf hg
  obtain ⟨b, hbsum, hb⟩ := Hs x₀ i
  have hAo := isOpen_exreplAnnulus x₀ i
  set ℓ : ℤ := i - 2 with hℓ
  set cen := exreplCentre x₀ i with hcen
  have hk₁ : (fun _ : Fin d ↦ (27 : ℤ)) ∈ exreplIdx d := by
    simp only [exreplIdx, Set.mem_ofPred_eq, Int.cast_ofNat]
    rw [pi_norm_const]
    norm_num
  have hZ0 : 0 ≤ Z := by
    have := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) 1 (cen fun _ ↦ 27) ℓ a σ
    linarith [hZ _ hk₁]
  -- the cubes of `𝒯`
  have hTA : ∀ k ∈ exreplIdxFin d, cube (cen k) ℓ ⊆ (exreplAnnulus x₀ i) := fun k hk ↦
    exreplCube_subset_annulus x₀ i (mem_exreplIdxFin.1 hk)
  have hsubk : ∀ k ∈ exreplIdxFin d, rotCube (1 : Mat d) (cen k) ℓ ⊆ (exreplAnnulus x₀ i) := fun k hk ↦ by
    rw [compare_rotCube_one]; exact hTA k hk
  set v : ℝ := ((3 : ℝ) ^ ℓ) ^ d with hv
  have hv0 : 0 < v := by positivity
  have hvol : ∀ k, (volume (cube (cen k) ℓ)).toReal = v := fun k ↦ TwoLevel.chain_volume_cube _ _
  have hAfin : volume (exreplAnnulus x₀ i) ≠ ∞ :=
    ne_top_of_le_ne_top (volume_cube_lt_top x₀ (i + 2)).ne (measure_mono (exreplAnnulus_subset x₀ i))
  have : IsFiniteMeasure (volume.restrict (exreplAnnulus x₀ i)) := isFiniteMeasure_restrict.2 hAfin
  -- energies
  have hE : ∀ u : H1Function (exreplAnnulus x₀ i), IntegrableOn (fun p ↦ ν * vecNormSq (u.grad p)) (exreplAnnulus x₀ i) := fun u ↦ by
    have := integrable_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦ (u.gradMemL2 j).integrable_sq
    exact (this.congr (ae_of_all _ fun p ↦ by simp [vecNormSq, vecDot, pow_two])).const_mul ν
  have hD : ∀ (u : H1Function (exreplAnnulus x₀ i)) k, √(ν * volumeAverage (cube (cen k) ℓ) fun p ↦ vecNormSq (u.grad p)) =
      √(∫ y in cube (cen k) ℓ, ν * vecNormSq (u.grad y)) / √v := by
    intro u k
    rw [volumeAverage, hvol, ← mul_assoc, mul_comm ν, mul_assoc, ← integral_const_mul,
      Real.sqrt_mul (inv_nonneg.2 hv0.le), Real.sqrt_inv, div_eq_inv_mul]
  have hpos : ∀ k, 0 < volume (cube (cen k) ℓ) := fun k ↦ volume_cube_pos _ _
  have hfinT : ∀ k, volume (cube (cen k) ℓ) ≠ ∞ := fun k ↦ (volume_cube_lt_top _ _).ne
  have hgT : ∀ k ∈ exreplIdxFin d, MemLp g 2 (volume.restrict (cube (cen k) ℓ)) := fun k hk ↦
    g.memL2.mono_measure (Measure.restrict_mono (hTA k hk) le_rfl)
  set t := √σ with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hσ
  have hs0 : 0 < √v := Real.sqrt_pos.2 hv0
  set eg : (Fin d → ℤ) → ℝ := fun k ↦ √(∫ y in cube (cen k) ℓ, ν * vecNormSq (g.grad y)) with heg
  set ef : (Fin d → ℤ) → ℝ := fun k ↦ √(∫ y in cube (cen k) ℓ, ν * vecNormSq (f.grad y)) with hef
  set Sg := ∑ k ∈ exreplIdxFin d, eg k with hSg
  set Sf := ∑ k ∈ exreplIdxFin d, ef k with hSf
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _
  -- oscillations and the chain of averages
  set m : (Fin d → ℤ) → ℝ := fun k ↦ volumeAverage (cube (cen k) ℓ) g with hm
  set osc : (Fin d → ℤ) → ℝ := fun k ↦ normalizedL2On (cube (cen k) ℓ) (fun y ↦ g y - m k) with hosc
  have hosc0 : ∀ k, 0 ≤ osc k := fun k ↦ Real.sqrt_nonneg _
  have hoscb : ∀ k ∈ exreplIdxFin d, osc k ≤ Co * 3 ^ ℓ * Z * t⁻¹ * (eg k / √v) := fun k hk ↦ by
    have := Ho hAo (cen k) ℓ (hsubk k hk) a ha ν hν hs σ Z hσ (hZ k (mem_exreplIdxFin.1 hk)) g hg
    rw [compare_rotCube_one, hD g k] at this
    exact this
  have hadj : ∀ k k', (exreplGraph d).Adj k k' → |m k - m k'| ≤ 3 / 2 * osc k + 3 / 2 * osc k' := by
    intro k k' h
    obtain ⟨hk, hk', -⟩ := exreplGraph_adj.1 h
    obtain ⟨o1, o2⟩ := exrepl_adj_overlap x₀ i h
    refine (exrepl_bil_glue (hfinT k) (hfinT k') (hpos k) (hpos k') o1 o2 (hgT k (mem_exreplIdxFin.2 hk))
      (hgT k' (mem_exreplIdxFin.2 hk'))).trans (le_of_eq ?_)
    ring
  set k₁ : Fin d → ℤ := fun _ ↦ 27 with hk₁def
  set c := m k₁ with hc
  have hchain : ∀ k ∈ exreplIdxFin d, |m k - c| ≤ 3 * (Co * 3 ^ ℓ * Z * t⁻¹ * (Sg / √v)) := by
    intro k hk
    have h := exrepl_chain_bound hd m (fun k ↦ 3 / 2 * osc k) (fun k ↦ by have := hosc0 k; positivity)
      (fun k k' h ↦ hadj k k' h) (mem_exreplIdxFin.1 hk) hk₁
    refine h.trans ?_
    rw [← Finset.mul_sum, ← mul_assoc, show (2 : ℝ) * (3 / 2) = 3 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.sum_le_sum hoscb).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_div]
  have hnb : ∀ k ∈ exreplIdxFin d, √(volumeAverage (cube (cen k) ℓ) fun y ↦ (g y - c) ^ 2) ≤
      Co * 3 ^ ℓ * Z * t⁻¹ * (eg k + 3 * Sg) / √v := by
    intro k hk
    refine (exrepl_bil_var (hfinT k) (hpos k) (hgT k hk) c).trans ?_
    have := add_le_add (hoscb k hk) (hchain k hk)
    refine this.trans (le_of_eq ?_)
    field_simp
  have hXY : (3 : ℝ) ^ (-i) * 3 ^ ℓ = 1 / 9 := by
    rw [← zpow_add₀ (by norm_num), show -i + ℓ = -2 by omega]
    norm_num
  -- the bound on each cube
  have hcube : ∀ k ∈ exreplIdxFin d, |∫ p in cube (cen k) ℓ,
      vecDot (b k p) (matVecMul (a p) (f.grad p)) * (g p - c)| ≤
        Cc * Cs * (1 / 9 + Co) * Z ^ 2 * ef k * (eg k + Sg) := by
    intro k hk
    obtain ⟨hdiff, -, -, hM, hDf⟩ := hb k hk
    have hL : ∀ y y', ‖b k y - b k y'‖ ≤ Cs * ((3 : ℝ) ^ (-i)) ^ 2 * ‖y - y'‖ := fun y y' ↦ by
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := b k)
        (fun x _ ↦ (hdiff.differentiable (by simp)) x) (fun x _ ↦ hDf x) (Set.mem_univ y') (Set.mem_univ y)
    have h := Hc hAo (cen k) ℓ (hsubk k hk) a ha ν hν hs σ Z hσ (hZ k (mem_exreplIdxFin.1 hk)) f g hf hg
      (b k) (Cs * 3 ^ (-i)) (Cs * ((3 : ℝ) ^ (-i)) ^ 2) c (by positivity) hM hL
    rw [compare_rotCube_one] at h
    have key := exrepl_bil_arith (Cc := Cc) (Cs := Cs) (Co := Co) (Z := Z) (s := √v) (t := t)
      (X := 3 ^ (-i)) (Y := 3 ^ ℓ) (ef := ef k) (eg := eg k) (Sg := Sg) hs0 ht0 hXY (by positivity)
      (by positivity) hCc.le hCs0 hCo.le hZ0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hSg0 (hD f k)
      (hD g k) (hnb k hk) h
    have hI : ∫ p in cube (cen k) ℓ, vecDot (b k p) (matVecMul (a p) (f.grad p)) * (g p - c) =
        v * volumeAverage (cube (cen k) ℓ) fun p ↦ vecDot (b k p) (matVecMul (a p) (f.grad p)) * (g p - c) := by
      rw [volumeAverage, hvol, ← mul_assoc, mul_inv_cancel₀ hv0.ne', one_mul]
    rw [hI, abs_mul, abs_of_pos hv0, ← Real.sq_sqrt hv0.le]
    exact key
  refine ⟨c, ?_⟩
  rw [exrepl_bil_decomp x₀ i ha f g c b hbsum fun k hk ↦
    ⟨(hb k hk).1, (hb k hk).2.2.1, Cs * 3 ^ (-i), (hb k hk).2.2.2.1⟩]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcube).trans ?_)
  set C1 := Cc * Cs * (1 / 9 + Co) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  have hegS : ∀ k ∈ exreplIdxFin d, eg k ≤ Sg := fun k hk ↦
    Finset.single_le_sum (f := eg) (fun k _ ↦ Real.sqrt_nonneg _) hk
  have h1 : ∑ k ∈ exreplIdxFin d, C1 * Z ^ 2 * ef k * (eg k + Sg) ≤ 2 * C1 * Z ^ 2 * (Sf * Sg) := by
    calc _ ≤ ∑ k ∈ exreplIdxFin d, C1 * Z ^ 2 * (2 * Sg) * ef k := Finset.sum_le_sum fun k hk ↦ by
          have := mul_le_mul_of_nonneg_left (hegS k hk) (Real.sqrt_nonneg
            (∫ y in cube (cen k) ℓ, ν * vecNormSq (f.grad y)))
          have h0 : 0 ≤ C1 * Z ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left (show ef k * (eg k + Sg) ≤ ef k * (2 * Sg) by
            nlinarith [Real.sqrt_nonneg (∫ y in cube (cen k) ℓ, ν * vecNormSq (f.grad y))]) h0]
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hsq : ∀ u : H1Function (exreplAnnulus x₀ i), ∑ k ∈ exreplIdxFin d,
      √(∫ y in cube (cen k) ℓ, ν * vecNormSq (u.grad y)) ≤
        √N * √((3 : ℝ) ^ d) * √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (u.grad p)) := by
    intro u
    refine (exrepl_sum_sqrt_le _ _ fun k ↦ integral_nonneg fun _ ↦
      mul_nonneg hν.le (vecNormSq_nonneg _)).trans ?_
    rw [← Real.sqrt_mul hN0, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (exrepl_sum_integral_le x₀ i
      (fun p ↦ mul_nonneg hν.le (vecNormSq_nonneg _)) (hE u)) hN0
  have hf0 := Real.sqrt_nonneg (∫ p in exreplAnnulus x₀ i, ν * vecNormSq (f.grad p))
  have hg0 := Real.sqrt_nonneg (∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p))
  have hSf0 : 0 ≤ Sf := Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _
  have h2 : Sf * Sg ≤ N * 3 ^ d * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (f.grad p)) *
      √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p))) := by
    refine (mul_le_mul (hsq f) (hsq g) hSg0 (by positivity)).trans (le_of_eq ?_)
    have e1 := Real.mul_self_sqrt hN0
    have e2 := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 3 ^ d)
    calc _ = (√N * √N) * (√((3 : ℝ) ^ d) * √((3 : ℝ) ^ d)) * (√(∫ p in exreplAnnulus x₀ i,
          ν * vecNormSq (f.grad p)) * √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p))) := by ring
      _ = _ := by rw [e1, e2]
  have h3 : 0 ≤ √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (f.grad p)) *
      √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p)) := mul_nonneg hf0 hg0
  have h4 : 0 ≤ Z ^ 2 * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (f.grad p)) *
      √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p))) := mul_nonneg (sq_nonneg _) h3
  calc _ ≤ 2 * C1 * Z ^ 2 * (Sf * Sg) := h1
    _ ≤ 2 * C1 * Z ^ 2 * (N * 3 ^ d * (√(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (f.grad p)) *
        √(∫ p in exreplAnnulus x₀ i, ν * vecNormSq (g.grad p)))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC10 hN0) (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ d) h4)]

end IntermittentField
