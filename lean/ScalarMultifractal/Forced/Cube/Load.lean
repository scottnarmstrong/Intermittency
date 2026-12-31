module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Shared.Ellipticity
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-! # One cube with a load (Lemma 13.2)

Source: `sections/14-forced.tex:62-74`. On `V = x + □_r` let `-∇·a∇φ = ∇·g` with the symmetric part
of `a` equal to `ν`, let `H` be a constant antisymmetric matrix, `Z ≥ 1 + ℰ_{1/32}(V; a - H, σ)`,
`E = ⨍_V ν|∇φ|²` and `Γ = σ⁻¹ 3^{r/2} 𝔥_{1/4}(g; V)²`. Clauses (a), (b), (c) are `foCube_load`; the
comparator `σ` is any positive number (`σ̄_r` in the paper), and the constant depends on `d` only.
Clause (d) is `foCube_gamma`, for any load, with the size `δ_r(V; g)` in place of its bound
`Φ_r`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- **Lemma 13.2(d)**: `Γ ≤ C σ̄_r δ_r(V; g)²`. -/
theorem foCube_gamma (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σbar : ℤ → ℝ) (x : Vec d) (r : ℤ) (g : Vec d → Vec d), 0 < σbar r →
      ENNReal.ofReal ((σbar r)⁻¹ * (3 : ℝ) ^ ((r : ℝ) / 2)) * fracSeminorm (1 / 4)
        (cube x r) g ^ 2 ≤
        ENNReal.ofReal (C * σbar r) * sizeDelta σbar r (cube x r) g ^ 2 := by
  obtain ⟨C, hC, H⟩ := fracSeminorm_le_holderHalfSeminorm d
  refine ⟨1 + C ^ 2, le_add_of_nonneg_right (sq_nonneg C), fun σbar x r g hσ ↦ ?_⟩
  have h := H (1 / 4) ⟨by norm_num, le_rfl⟩ 1 (one_mem _) x r g
  rw [compare_rotCube_one] at h
  have h3 : ((3 : ℝ) ^ ((1 / 2 - 1 / 4) * (r : ℝ))) ^ 2 = 3 ^ ((r : ℝ) / 2) := by
    rw [← Real.rpow_mul_natCast three_pos.le]
    congr 1
    push_cast
    ring
  refine (mul_le_mul' le_rfl (pow_le_pow_left' h 2)).trans ?_
  rw [sizeDelta, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [mul_pow, h3, mul_pow]
  have h4 : 0 ≤ (σbar r)⁻¹ * ((3 : ℝ) ^ ((r : ℝ) / 2)) ^ 2 := by positivity
  calc _ = C ^ 2 * ((σbar r)⁻¹ * ((3 : ℝ) ^ ((r : ℝ) / 2)) ^ 2) := by ring
    _ ≤ (1 + C ^ 2) * ((σbar r)⁻¹ * ((3 : ℝ) ^ ((r : ℝ) / 2)) ^ 2) := by linarith only [h4]
    _ = _ := by field_simp

/-- The right side of (2.79), squared, with `σ λ⁻¹ ≤ 4 Z²`. -/
private theorem poincare_factor_le {lam σ Z C A B E G : ℝ} (hlam : 0 < lam) (hσ : 0 < σ)
    (hZ : 1 ≤ Z) (h : σ * lam⁻¹ ≤ 4 * Z ^ 2) (hE : 0 ≤ E) :
    σ * (C * A * lam ^ (-(1 / 2) : ℝ) * Real.sqrt E + C * B * lam⁻¹ * G) ^ 2 ≤
      32 * C ^ 2 * (A ^ 2 + B ^ 2) * Z ^ 4 * (E + σ⁻¹ * G ^ 2) := by
  have hli := inv_pos.2 hlam
  have hsq : (lam ^ (-(1 / 2) : ℝ)) ^ 2 = lam⁻¹ := by
    rw [← Real.rpow_mul_natCast hlam.le, ← Real.rpow_neg_one]
    norm_num
  have hZ2 : 1 ≤ Z ^ 2 := one_le_pow₀ hZ
  have h₁ : σ * lam⁻¹ ≤ 16 * Z ^ 4 := h.trans (by nlinarith only [hZ2])
  have h₂ : (σ * lam⁻¹) ^ 2 ≤ 16 * Z ^ 4 :=
    (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by ring)
  have b₁ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (C * A) ^ 2 * E)
  have b₂ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (C * B) ^ 2 * (σ⁻¹ * G ^ 2))
  have c₁ : 0 ≤ C ^ 2 * B ^ 2 * Z ^ 4 * E := by positivity
  have c₂ : 0 ≤ C ^ 2 * A ^ 2 * Z ^ 4 * (σ⁻¹ * G ^ 2) := by positivity
  calc _ ≤ σ * (2 * ((C * A * lam ^ (-(1 / 2) : ℝ) * Real.sqrt E) ^ 2 +
        (C * B * lam⁻¹ * G) ^ 2)) := mul_le_mul_of_nonneg_left add_sq_le hσ.le
    _ = 2 * ((C * A) ^ 2 * E * (σ * lam⁻¹) + (C * B) ^ 2 * (σ⁻¹ * G ^ 2) * (σ * lam⁻¹) ^ 2) := by
        rw [mul_pow, mul_pow, hsq, Real.sq_sqrt hE]
        field_simp
    _ ≤ _ := by linarith only [b₁, b₂, c₁, c₂]

/-- The ellipticity factors of (2.91) with both exponents `1/8`: the ratio has the exponent `7/6`,
and `Z^{20/3} ≤ Z^7`. -/
private theorem ratio_factor_le {lam Lam σ Z S K G : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hσ : 0 < σ) (hZ : 1 ≤ Z) (h : σ⁻¹ * Lam + σ * lam⁻¹ ≤ 4 * Z ^ 2) (hK : 0 ≤ K) (hS : 0 ≤ S) :
    (Lam / lam) ^ (7 / 6 : ℝ) * (lam * S + K * lam⁻¹ * G ^ 2) ≤
      256 * (1 + K) * Z ^ 7 * (σ * S + σ⁻¹ * G ^ 2) := by
  set P := 4 * Z ^ 2 with hP
  have hP1 : 1 ≤ P := by linarith only [one_le_pow₀ hZ (n := 2), hP]
  have hP0 : 0 < P := by linarith only [hP1]
  have hp : 0 ≤ σ⁻¹ * Lam := by positivity
  have hq : 0 ≤ σ * lam⁻¹ := by positivity
  have h₁ : σ⁻¹ * Lam ≤ P := by linarith only [h, hq]
  have h₂ : σ * lam⁻¹ ≤ P := by linarith only [h, hp]
  have hx : 0 ≤ Lam / lam := div_nonneg hLam hlam.le
  have hr : Lam / lam ≤ P ^ (2 : ℝ) := by
    calc Lam / lam = σ⁻¹ * Lam * (σ * lam⁻¹) := by field_simp
      _ ≤ P * P := mul_le_mul h₁ h₂ hq hP0.le
      _ = _ := by rw [Real.rpow_two, sq]
  have hpow (t : ℝ) (ht : 0 ≤ t) (ht' : 2 * t + 1 ≤ 10 / 3) :
      (Lam / lam) ^ t * P ≤ 256 * Z ^ 7 := by
    calc (Lam / lam) ^ t * P ≤ (P ^ (2 : ℝ)) ^ t * P :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hr ht) hP0.le
      _ = P ^ (2 * t + 1) := by rw [← Real.rpow_mul hP0.le, Real.rpow_add_one hP0.ne']
      _ ≤ P ^ (10 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 ht'
      _ = 4 ^ (10 / 3 : ℝ) * Z ^ (20 / 3 : ℝ) := by
          rw [hP, Real.mul_rpow (by norm_num) (sq_nonneg Z), ← Real.rpow_natCast_mul (by linarith)]
          norm_num
      _ ≤ 4 ^ (4 : ℝ) * Z ^ (7 : ℝ) := mul_le_mul
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
          (Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)) (by positivity) (by positivity)
      _ = _ := by
          norm_cast
  have e₁ : (Lam / lam) ^ (7 / 6 : ℝ) * lam ≤ 256 * Z ^ 7 * σ := by
    have h6 : (Lam / lam) ^ (7 / 6 : ℝ) = (Lam / lam) ^ (1 / 6 : ℝ) * (Lam / lam) := by
      rw [← Real.rpow_add_one' hx (by norm_num)]
      norm_num
    calc _ = (Lam / lam) ^ (1 / 6 : ℝ) * (σ⁻¹ * Lam) * σ := by
          rw [h6]
          field_simp
      _ ≤ (Lam / lam) ^ (1 / 6 : ℝ) * P * σ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpow _ (by norm_num) (by norm_num)) hσ.le
  have e₂ : (Lam / lam) ^ (7 / 6 : ℝ) * lam⁻¹ ≤ 256 * Z ^ 7 * σ⁻¹ := by
    calc _ = (Lam / lam) ^ (7 / 6 : ℝ) * (σ * lam⁻¹) * σ⁻¹ := by field_simp
      _ ≤ (Lam / lam) ^ (7 / 6 : ℝ) * P * σ⁻¹ := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpow _ (by norm_num) (by norm_num))
          (inv_nonneg.2 hσ.le)
  have f₁ := mul_le_mul_of_nonneg_right e₁ hS
  have f₂ := mul_le_mul_of_nonneg_right e₂ (by positivity : 0 ≤ K * G ^ 2)
  have f₃ : 0 ≤ Z ^ 7 * (K * (σ * S)) := by positivity
  have f₄ : 0 ≤ Z ^ 7 * (σ⁻¹ * G ^ 2) := by positivity
  linarith only [f₁, f₂, f₃, f₄]

/-- The energy density of `a` and of `a - H` is `ν |ζ|²`. -/
private theorem energy_shift {ν : ℝ} {A H : Mat d} (hH : matTranspose H = -H)
    (hA : ∀ ζ, vecDot ζ (matVecMul A ζ) = ν * vecNormSq ζ) (ζ : Vec d) :
    vecDot ζ (matVecMul (A - H) ζ) = ν * vecNormSq ζ := by
  rw [← vecDot_matVecMul_symmPart, FirstOrder.foSymmPart_sub hH, vecDot_matVecMul_symmPart, hA]

/-- **Lemma 13.2(a)–(c), one cube with a load**, on `V = x + □_r`. As
`[F]²_{B^{-1/4}_{2,2}(V)} = ∑_{j ≥ 0} 3^{(r-j)/2} ‖P_j F‖²` in the notation of the paper, the left
side of the first bound is `σ ∑_j 3^{-j/2} ‖P_j ∇φ‖²`. -/
theorem foCube_load (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : Vec d) (r : ℤ) (a : CoeffField d) (ν σ Z : ℝ) (H : Mat d), 0 <
      ν → 0 < σ →
      IsUniformlyElliptic (cube x r) a → (∀ y ζ, vecDot ζ (matVecMul (a y) ζ) = ν * vecNormSq ζ) →
      matTranspose H = -H → 1 + homogErrorS (1 / 32) 1 x r (fun y ↦ a y - H) σ ≤ Z →
      ∀ (φ : H1Function (cube x r)) (g : Vec d → Vec d), MemVectorL2 (cube x r) g →
      fracSeminorm (1 / 4) (cube x r) g ≠ ⊤ → IsDivFormWeakSolutionOn a (cube x r) φ g →
      let E := volumeAverage (cube x r) fun y ↦ ν * vecNormSq (φ.grad y)
      let Γ := σ⁻¹ * (3 : ℝ) ^ ((r : ℝ) / 2) * (fracSeminorm (1 / 4) (cube x r) g).toReal ^ 2
      ENNReal.ofReal (σ * (3 : ℝ) ^ (-((r : ℝ) / 2))) * besovNegSeminorm (1 / 4) 1 x r φ.grad ^ 2 ≤
          ENNReal.ofReal (C * Z ^ 4 * (E + Γ)) ∧
      σ * cubeOscillation (cube x r) r φ.toFun ^ 2 ≤ C * Z ^ 4 * (E + Γ) ∧
      volumeAverage (cube x (r - 2)) (fun y ↦ ν * vecNormSq (φ.grad y)) ≤
        C * Z ^ 7 * (σ * cubeOscillation (cube x r) r φ.toFun ^ 2 + Γ) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_coarsePoincare_forced_rotCube d
  obtain ⟨C₂, hC₂, H₂⟩ := exists_cubeOscillation_le_besovNegSeminorm d
  obtain ⟨C₃, hC₃, H₃⟩ := exists_caccioppoli_forced_rotCube d
  let A : ℝ := (1 / 4) ^ (-(3 / 2) : ℝ)
  let B : ℝ := (1 / 4) ^ (-3 : ℝ)
  let K₁ : ℝ := 32 * C₁ ^ 2 * (A ^ 2 + B ^ 2)
  let K₂ : ℝ := (C₂ * (3 / 4 : ℝ)⁻¹) ^ 2 * K₁
  let D : ℝ := (1 - 2 * (1 / 8))⁻¹ * (1 / 8 : ℝ) ^ (-11 : ℝ)
  let J : ℝ := (C₃ / (1 - 1 / 8 - 1 / 8)) ^ (2 + 4 * (1 / 8) / (1 - 1 / 8 - 1 / 8) : ℝ)
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (by positivity)
  have hJ : 0 ≤ J := Real.rpow_nonneg (div_nonneg hC₃.le (by norm_num)) _
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ J * (256 * (1 + D)) := by positivity
  refine ⟨1 + K₁ + K₂ + J * (256 * (1 + D)), by linarith only [hK₁, hK₂, hK₃], ?_⟩
  intro x r a ν σ Z H hν hσ ha hs hH hZ φ g hg hfin hφ E Γ
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  replace H₁ := H₁ 1 h1 x r
  replace H₂ := H₂ 1 h1 x r
  replace H₃ := H₃ 1 h1 x r
  have htr := localizedZeroTraceFunctionOn_rotCube h1 x (z := 0) (l := r)
    (TwoLevel.chainA_cube_subset 0 (by lia))
  rw [add_zero] at htr
  rw [compare_rotCube_one] at H₁ H₂ H₃ htr
  have : IsFiniteMeasure (volume.restrict (cube x r)) :=
    isFiniteMeasure_restrict.2 (compare_cube_domain x r).2.2.1
  -- the field `b = a - H`
  let b : CoeffField d := fun y ↦ a y - H
  have hb : IsUniformlyElliptic (cube x r) b := by
    simpa only [b, sub_eq_add_neg] using
      ha.add_constant_skew ((Matrix.transpose_neg H).trans (congrArg Neg.neg hH))
  have hφb := FirstOrder.isDivFormWeakSolutionOn_sub_const_skew (compare_cube_domain x r).1 ha hH hφ
  have he := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) 1 x r b σ
  have hZ1 : 1 ≤ Z := by linarith only [hZ, he]
  have hZ0 : 0 ≤ Z := by linarith only [hZ1]
  have hsq := pow_le_pow_left₀ (by linarith only [he]) hZ 2
  have hell {q : ℝ} (hq : q = 2 ∧ 1 / 32 ≤ (1 / 8 : ℝ) ∨ q = 1 ∧ 2 * (1 / 32) ≤ (1 / 8 : ℝ)) :
      σ⁻¹ * upperEllipticity (1 / 8) (.finite q) 1 x r b +
        σ * (lowerEllipticity (1 / 8) (.finite q) 1 x r b)⁻¹ ≤ 4 * Z ^ 2 :=
    (LocalStability.ellipticity_le_of_homogErrorS (by norm_num) hσ hq 1 x r b).trans
      (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hadm {q : ℝ} (hq : 1 ≤ q) : (Book.Ch02.MultiscaleExponent.finite q).IsAdmissible := hq
  have hlam {q : ℝ} (hq : 1 ≤ q) : 0 < lowerEllipticity (1 / 8) (.finite q) 1 x r b :=
    lambdaSq_pos _ _ (by norm_num) (hadm hq)
  have hLam {q : ℝ} (hq : 1 ≤ q) : 0 ≤ upperEllipticity (1 / 8) (.finite q) 1 x r b :=
    LambdaSq_nonneg _ _ (by norm_num) (hadm hq)
  -- the energy and the load
  have hen (U : Set (Vec d)) : volumeAverage U
      (fun y ↦ vecDot (φ.grad y) (matVecMul (b y) (φ.grad y))) =
      volumeAverage U fun y ↦ ν * vecNormSq (φ.grad y) :=
    congrArg (volumeAverage U) (funext fun y ↦ energy_shift hH (hs y) _)
  have hE : 0 ≤ E := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ mul_nonneg hν.le (vecNormSq_nonneg _))
  let t : ℝ := (3 : ℝ) ^ ((1 / 4 : ℝ) * r)
  have ht : 0 < t := Real.rpow_pos_of_pos three_pos _
  have ht2 : t ^ 2 = (3 : ℝ) ^ ((r : ℝ) / 2) := by
    rw [← Real.rpow_mul_natCast three_pos.le]
    congr 1
    push_cast
    ring
  let G : ℝ := t * (fracSeminorm (1 / 4) (cube x r) g).toReal
  have hΓ : Γ = σ⁻¹ * G ^ 2 := by
    simp only [Γ, G, mul_pow, ht2, mul_assoc]
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; positivity
  have hS : 0 ≤ Z ^ 4 * (E + Γ) := by positivity
  have hO : 0 ≤ cubeOscillation (cube x r) r φ.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  -- the coarse-grained Poincaré inequality
  obtain ⟨W, hW, hBW, hσW⟩ : ∃ W : ℝ, 0 ≤ W ∧
      besovNegSeminorm (1 / 4) 1 x r φ.grad ≤ ENNReal.ofReal (t * W) ∧
      σ * W ^ 2 ≤ K₁ * (Z ^ 4 * (E + Γ)) := by
    have h := (H₁ b hb (1 / 4) (by norm_num) (by norm_num) g hg hfin φ hφb).1
    rw [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, hen] at h
    have hl := hlam (q := 2) (by norm_num)
    refine ⟨_, ?_, h, ?_⟩
    · positivity
    · rw [hΓ]
      refine le_of_le_of_eq
        (poincare_factor_le hl hσ hZ1 ((le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 hσ.le)
        (hLam (by norm_num)))).trans (hell (.inl ⟨rfl, by norm_num⟩))) hE)
        (mul_assoc _ _ _)
  have hosc : cubeOscillation (cube x r) r φ.toFun ≤ C₂ * (3 / 4 : ℝ)⁻¹ * W := by
    have h := H₂ (3 / 4) (by norm_num) (by norm_num) φ
    rw [show 1 - (3 / 4 : ℝ) = 1 / 4 by norm_num] at h
    replace h := h.trans (mul_le_mul' le_rfl hBW)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    have ht' : (3 : ℝ) ^ ((3 / 4 - 1 : ℝ) * r) * t = 1 := by
      rw [← Real.rpow_add three_pos]
      ring_nf
      exact Real.rpow_zero 3
    calc _ ≤ _ := h
      _ = C₂ * (3 / 4 : ℝ)⁻¹ * W * ((3 : ℝ) ^ ((3 / 4 - 1 : ℝ) * r) * t) := by ring
      _ = _ := by rw [ht', mul_one]
  refine ⟨?_, ?_, ?_⟩
  · refine (mul_le_mul' le_rfl (pow_le_pow_left' hBW 2)).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, ht2, Real.rpow_neg three_pos.le]
    have h3 : (0 : ℝ) < 3 ^ ((r : ℝ) / 2) := by positivity
    calc _ = σ * W ^ 2 := by field_simp
      _ ≤ K₁ * (Z ^ 4 * (E + Γ)) := hσW
      _ ≤ (1 + K₁ + K₂ + J * (256 * (1 + D))) * (Z ^ 4 * (E + Γ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hK₂, hK₃]) hS
      _ = _ := by ring
  · calc _ ≤ σ * (C₂ * (3 / 4 : ℝ)⁻¹ * W) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hO hosc 2) hσ.le
      _ = (C₂ * (3 / 4 : ℝ)⁻¹) ^ 2 * (σ * W ^ 2) := by ring
      _ ≤ (C₂ * (3 / 4 : ℝ)⁻¹) ^ 2 * (K₁ * (Z ^ 4 * (E + Γ))) :=
          mul_le_mul_of_nonneg_left hσW (sq_nonneg _)
      _ = K₂ * (Z ^ 4 * (E + Γ)) := by ring
      _ ≤ (1 + K₁ + K₂ + J * (256 * (1 + D))) * (Z ^ 4 * (E + Γ)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hK₁, hK₃]) hS
      _ = _ := by ring
  -- the Caccioppoli inequality for `φ - (φ)_V`
  let v := φ.addConst (-volumeAverage (cube x r) φ.toFun)
  have hgrad : v.grad = φ.grad := funext fun p ↦ H1Function.grad_addConst _ _ p
  have hv : IsDivFormWeakSolutionOn b (cube x r) v g := fun ψ ↦ by
    rw [hgrad]
    exact hφb ψ
  have h0 : (0 : Vec d) ∈ openCubeSet (originCube d r) := by
    rw [mem_openCubeSet_originCube_iff]
    have h3 : (0 : ℝ) < 3 ^ r := by positivity
    intro i
    constructor <;> simp only [Pi.zero_apply] <;> linarith only [h3]
  have key := H₃ b hb (1 / 8) (1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) g hg (by rwa [show 2 * (1 / 8 : ℝ) = 1 / 4 by norm_num]) 0 h0 v hv
  rw [add_zero] at key
  replace key := key (htr v)
  have hosc2 : (3 : ℝ) ^ (-2 * (r : ℝ)) * volumeAverage (cube x r) (fun y ↦ v.toFun y ^ 2) =
      cubeOscillation (cube x r) r φ.toFun ^ 2 := by
    rw [cubeOscillation, normalizedL2On, mul_pow, Real.sq_sqrt (volumeAverage_sq_nonneg _ _),
      ← Real.rpow_intCast, ← Real.rpow_mul_natCast three_pos.le]
    push_cast
    rw [neg_mul, neg_mul, mul_comm (r : ℝ)]
    rfl
  rw [compare_rotCube_one, Set.inter_eq_right.2 (TwoLevel.chainA_cube_subset x (by lia)),
    hgrad, hen,
    mul_assoc (lowerEllipticity _ _ _ _ _ _), hosc2, mul_assoc J,
    show (1 - 1 / 8 : ℝ) / (1 - 1 / 8 - 1 / 8) = 7 / 6 by norm_num,
    show (3 : ℝ) ^ (2 * (1 / 8 : ℝ) * r) * (fracSeminorm (2 * (1 / 8)) (cube x r) g).toReal = G by
      norm_num [G, t]] at key
  have hR : 0 ≤ Z ^ 7 * (σ * cubeOscillation (cube x r) r φ.toFun ^ 2 + Γ) := by positivity
  calc _ ≤ _ := key
    _ ≤ J * (256 * (1 + D) * Z ^ 7 * (σ * cubeOscillation (cube x r) r φ.toFun ^ 2 +
      σ⁻¹ * G ^ 2)) :=
        mul_le_mul_of_nonneg_left (ratio_factor_le (hlam le_rfl) (hLam le_rfl) hσ hZ1
          (hell (.inr ⟨rfl, by norm_num⟩)) hD (sq_nonneg _)) hJ
    _ = J * (256 * (1 + D)) * (Z ^ 7 * (σ * cubeOscillation (cube x r) r φ.toFun ^ 2 + Γ)) := by
        rw [hΓ]
        ring
    _ ≤ (1 + K₁ + K₂ + J * (256 * (1 + D))) *
        (Z ^ 7 * (σ * cubeOscillation (cube x r) r φ.toFun ^ 2 + Γ)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hK₁, hK₂]) hR
    _ = _ := by ring

end ScalarMultifractal.Forced
