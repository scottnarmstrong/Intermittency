module

public import IntermittentField.Inviscid.Negative.Telescope
public import IntermittentField.Inviscid.Negative.Path.Cover
public import IntermittentField.Inviscid.Coarse.Bound
import IntermittentField.Inviscid.Negative.Cells
import AnomalousScaling.Model.Core.Facts

/-!
# The coarse bound for the cell averages of the gradient components

`sections/07-inviscid.tex:160-163`. For a weak solution `u` on `D` with energy
`ν ∫_D |∇u|² ≤ σ̄_0(ν) B` and `K_{a,ν} < ∞`, (e.inv.coarse) summed over all cells (a.e. cover of
`D`) gives `‖P_n ∂_i u‖_{L²(D)} ≤ (K B)^{1/2} 3^{-an/2}`, the hypothesis of
`ivneg_negative_abstract`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "D" => cube (0 : Vec d) 0

/-- `‖r‖ₑ² = r²` for a real `r` seen in `ℂ`. -/
theorem ivneg_enorm_sq_real (r : ℝ) : ‖(r : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-- From (e.inv.coarse) with majorant `G` of `|P_n f|²` and the energy bound `ν E ≤ σ B` to
`‖P_n f‖_{L²(D)} ≤ (K B)^{1/2} 3^{-an/2}`. -/
theorem ivneg_avg_le_of_coarse {n : ℤ} {f : Vec d → ℂ} {G : Vec d → ℝ≥0∞} {a ν σ E B : ℝ} {K : ℝ≥0∞}
    (hν : 0 < ν) (hσ : 0 < σ) (hE0 : 0 ≤ E) (hE : ν * E ≤ σ * B) (hK : K ≠ ⊤)
    (hG : ∫⁻ x in D, G x ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(a * n))) * K * ENNReal.ofReal (ν / σ) *
      ENNReal.ofReal E)
    (hpt : ∀ x ∈ D, ‖ivneg_avg n f x‖ₑ ^ 2 ≤ G x) :
    MemLp (ivneg_avg n f) 2 (volume.restrict D) ∧
      Real.sqrt (ivneg_sq (ivneg_avg n f)) ≤ Real.sqrt (K.toReal * B) * ((3 : ℝ) ^ n) ^ (-a / 2) := by
  obtain ⟨Kr, hKr, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ K = ENNReal.ofReal k :=
    ⟨K.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hK).symm⟩
  rw [ENNReal.toReal_ofReal hKr]
  have h1 : ν / σ * E ≤ B := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ]; linarith
  have hB : 0 ≤ B := le_trans (by positivity) h1
  have hlint : ∫⁻ x in D, ‖ivneg_avg n f x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(a * n)) * Kr * B) := by
    refine (setLIntegral_mono' (measurableSet_cube 0 0) hpt).trans (hG.trans ?_)
    rw [mul_assoc _ (ENNReal.ofReal (ν / σ)), ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ν / σ),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (-(a * n)) * Kr),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (-(a * n)))]
    gcongr
  have hfin : ∫⁻ x in D, ‖ivneg_avg n f x‖ₑ ^ 2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint
  have hm : AEStronglyMeasurable (ivneg_avg n f) (volume.restrict D) :=
    (ivneg_measurable_avg n f).aestronglyMeasurable
  refine ⟨ivneg_memLp_of_lintegral hm hfin, ?_⟩
  have hsq : ivneg_sq (ivneg_avg n f) ≤ (3 : ℝ) ^ (-(a * n)) * Kr * B := by
    rw [ivneg_sq_eq hm]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  refine (Real.sqrt_le_sqrt hsq).trans (le_of_eq ?_)
  have h3 : (0 : ℝ) < 3 := by norm_num
  have : Real.sqrt ((3 : ℝ) ^ (-(a * n))) = ((3 : ℝ) ^ n) ^ (-a / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h3.le, ← Real.rpow_intCast, ← Real.rpow_mul h3.le]
    congr 1; ring
  rw [mul_assoc, Real.sqrt_mul (by positivity), this, mul_comm]

/-- **(e.inv.coarse) for the components of `P_n ∇u`**, summed over `D`. -/
theorem ivneg_avg_bound (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (u : H1Function (cube (0 : Vec d) 0)) (hu : IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube 0 0) u 0)
    (hK : ivcoarse_K M a ν ω ≠ ⊤) {B : ℝ}
    (hE : ν.1 * ∫ x in D, vecNormSq (u.grad x) ≤ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * B)
    (i : Fin d) {n : ℤ} (hn : n ≤ 0) :
    MemLp (ivneg_avg n fun y ↦ ((u.grad y i : ℝ) : ℂ)) 2 (volume.restrict D) ∧
      Real.sqrt (ivneg_sq (ivneg_avg n fun y ↦ ((u.grad y i : ℝ) : ℂ))) ≤
        Real.sqrt ((ivcoarse_K M a ν ω).toReal * B) * ((3 : ℝ) ^ n) ^ (-a / 2) := by
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  have hb := ivcoarse_bound M a ν ω hn u hu (finite_cellIndex_of_le (d := d) hn).toFinset (fun z hz ↦ (Set.Finite.mem_toFinset _).1 hz)
  rw [← ivneg_setLIntegral_cells hn, ← ivneg_setLIntegral_cells hn] at hb
  have hI : ∫⁻ x in D, ENNReal.ofReal (vecNormSq (u.grad x)) =
      ENNReal.ofReal (∫ x in D, vecNormSq (u.grad x)) :=
    (ofReal_integral_eq_lintegral_ofReal (integrableOn_vecNormSq_h1Grad u)
      (Filter.Eventually.of_forall fun _ ↦ vecNormSq_nonneg _)).symm
  rw [hI] at hb
  refine ivneg_avg_le_of_coarse ν.2 (Annealed.sigmaBar _ _).2
    (integral_nonneg fun _ ↦ vecNormSq_nonneg _) hE hK hb fun x hx ↦ ?_
  have h : ivneg_avg n (fun y ↦ ((u.grad y i : ℝ) : ℂ)) x = ((ivcoarse_projection n u.grad x i : ℝ) : ℂ) :=
    ivneg_avg_ofReal hn (fun y ↦ u.grad y i) hx
  rw [h, ivneg_enorm_sq_real]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Finset.single_le_sum (f := fun j ↦ ivcoarse_projection n u.grad x j *
    ivcoarse_projection n u.grad x j) (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  simpa [vecNormSq, vecDot, sq] using this

end IntermittentField
