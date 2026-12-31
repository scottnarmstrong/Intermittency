module

public import AnomalousScaling.Prelim.Compare.Ellipticity
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Prelim.Shared.Ellipticity
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet2.FracSeminorm

/-!
# The interior Caccioppoli inequality on one cube

Clause (a), first display, of `l.pre.compare` (`sections/05-preliminaries.tex:388-392`, proof
`440-444`): ABK26 (2.91) with the indices `(1/2, s/3)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The two ratio factors of (2.91) after (e.pre.ellipticity). -/
private theorem ratio_le {lam Lam σ P α M H : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hσ : 0 < σ) (h1 : σ⁻¹ * Lam ≤ P) (h2 : σ * lam⁻¹ ≤ P) (hP : 1 ≤ P) (hα : 1 ≤ α)
    (hα6 : 2 * α + 1 ≤ 6) {K : ℝ} (hK : 0 ≤ K) :
    (Lam / lam) ^ α * (lam * M ^ 2 + K * lam⁻¹ * H ^ 2) ≤
      P ^ 6 * (σ * M ^ 2 + K * σ⁻¹ * H ^ 2) := by
  set p := σ⁻¹ * Lam with hp
  set q := σ * lam⁻¹ with hq
  have hp0 : 0 ≤ p := mul_nonneg (inv_nonneg.2 hσ.le) hLam
  have hq0 : 0 < q := mul_pos hσ (inv_pos.2 hlam)
  have hratio : Lam / lam = p * q := by rw [hp, hq]; field_simp
  have hlamq : lam = σ * q⁻¹ := by rw [hq]; field_simp
  have hpow : ∀ β : ℝ, -1 ≤ β → β ≤ 1 → p ^ α * q ^ (α + β) ≤ P ^ 6 := fun β hβ hβ' ↦ by
    have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
    calc p ^ α * q ^ (α + β) ≤ P ^ α * P ^ (α + β) :=
          mul_le_mul (Real.rpow_le_rpow hp0 h1 (by linarith))
            (Real.rpow_le_rpow hq0.le h2 (by linarith)) (Real.rpow_nonneg hq0.le _)
            (Real.rpow_nonneg hP0.le _)
      _ = P ^ (α + (α + β)) := (Real.rpow_add hP0 _ _).symm
      _ ≤ P ^ ((6 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP (by push_cast; linarith)
      _ = P ^ 6 := Real.rpow_natCast _ _
  have hA : (Lam / lam) ^ α * lam = σ * (p ^ α * q ^ (α + -1)) := by
    rw [hratio, Real.mul_rpow hp0 hq0.le, Real.rpow_add hq0, Real.rpow_neg_one, hlamq]
    ring
  have hB : (Lam / lam) ^ α * lam⁻¹ = σ⁻¹ * (p ^ α * q ^ (α + 1)) := by
    rw [hratio, Real.mul_rpow hp0 hq0.le, Real.rpow_add hq0, Real.rpow_one, hlamq, mul_inv,
      inv_inv]
    ring
  have h3 := mul_le_mul_of_nonneg_left (hpow (-1) le_rfl (by norm_num)) hσ.le
  have h4 := mul_le_mul_of_nonneg_left (hpow 1 (by norm_num) le_rfl) (inv_nonneg.2 hσ.le)
  rw [← hA] at h3
  rw [← hB] at h4
  have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg M)
  have h6 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hK (sq_nonneg H))
  linear_combination h5 + h6

/-- **`l.pre.compare` (a)**, the interior Caccioppoli inequality. -/
theorem exists_compare_caccioppoli (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (y : Vec d) (n : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R y n) a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (rotCube R y n), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d, MemVectorL2 (rotCube R y n) g →
        fracSeminorm s (rotCube R y n) g ≠ ∞ →
      ∀ u : H1Function (rotCube R y n), IsDivFormWeakSolutionOn a (rotCube R y n) u g →
      ∀ x : Vec d, (∀ i, |x i - y i| ≤ 1 / 3 * (3 : ℝ) ^ n) →
        (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage (rotCube R x (n - 2))
            fun p ↦ vecNormSq (u.grad p))) ≤
          C * (1 + homogErrorS (s / 8) R y n a σ) ^ 6 *
            (cubeOscillation (rotCube R y n) n u.toFun +
              σ⁻¹ * ((3 : ℝ) ^ (s * n) * (fracSeminorm s (rotCube R y n) g).toReal)) := by
  obtain ⟨C₁, hC₁, Hc⟩ := exists_caccioppoli_forced_rotCube d
  set A : ℝ := max 1 (24 / 11 * C₁) ^ (2 + 48 / 11 : ℝ) with hA
  obtain ⟨CI, hCI, Hidx⟩ := exists_fracSeminorm_le_of_index_le d
  set K : ℝ := 2 * (s / 3) ^ (-11 : ℝ) * CI ^ 2 with hK
  have hA0 : 0 < A := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg zero_le_two
    (Real.rpow_nonneg (by linarith) _)) (sq_nonneg _)
  refine ⟨Real.sqrt (A * 4 ^ 6 * (1 + K)), Real.sqrt_pos.2 (by positivity),
    fun R hR y n a ha ν hν has σ hσ g hg hfin ↦ ?_⟩
  set V := rotCube R y n with hV
  intro u hu x hx
  have hdom := rotCube_isDomain hR y n
  have : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  set E := homogErrorS (s / 8) R y n a σ with hE
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by linarith) ..
  set H := (3 : ℝ) ^ (s * n) * (fracSeminorm s V g).toReal with hH
  have hH0 : 0 ≤ H := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  set M := cubeOscillation V n u.toFun with hM
  have hM0 : 0 ≤ M := mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  -- the geometry of the patch
  set z : Vec d := x - y with hz
  have hzi : ∀ i, |z i| ≤ 1 / 3 * (3 : ℝ) ^ n := hx
  have hz0 : z ∈ openCubeSet (originCube d n) := by
    rw [mem_openCubeSet_originCube_iff]
    intro i
    have h := abs_le.1 (hzi i)
    constructor <;> linarith only [h.1, h.2, h3n]
  have hsub : ∀ k : ℤ, k ≤ n - 1 → cube z k ⊆ cube 0 n := by
    intro k hk p hp
    obtain ⟨w, hw, rfl⟩ := hp
    refine ⟨z + w, ?_, zero_vadd _ _⟩
    rw [mem_openCubeSet_originCube_iff] at hw ⊢
    intro i
    have h := abs_le.1 (hzi i)
    have hk3 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ n / 3 := by
      refine (zpow_le_zpow_right₀ (by norm_num) hk).trans_eq ?_
      rw [zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0), div_eq_mul_inv]
    simp only [Pi.add_apply]
    constructor <;> linarith only [h.1, h.2, hk3, (hw i).1, (hw i).2]
  have hyz : y + z = x := add_sub_cancel y x
  have hsubV : rotCube R x (n - 2) ⊆ V := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨w', hw', h⟩ := hsub (n - 2) (by lia) ⟨w, hw, rfl⟩
    refine ⟨y + w', ⟨w', ?_, rfl⟩, ?_⟩
    · exact hw'
    · congr 1
      have h' : w' = z + w := (zero_vadd (Vec d) w').symm.trans h
      change y + w' = x + w
      rw [h', ← add_assoc, hyz]
  have hinter : V ∩ rotCube R (y + z) (n - 2) = rotCube R x (n - 2) := by
    rw [hyz]
    exact Set.inter_eq_right.2 hsubV
  -- the solution with its mean removed
  set u' := u.addConst (-volumeAverage V u.toFun) with hu'
  have hgrad : u'.grad = u.grad := funext fun p ↦ H1Function.grad_addConst _ _ p
  have hsol : IsDivFormWeakSolutionOn a V u' g := fun φ ↦ by
    rw [hgrad]
    exact hu φ
  have htr := localizedZeroTraceFunctionOn_rotCube hR y (z := z) (l := n) (hsub _ le_rfl) u'
  have hfrac := Hidx R hR y n s (2 * (s / 3)) (by linarith) (by linarith) g
  have hfin' : fracSeminorm (2 * (s / 3)) V g ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hfrac
  have h := Hc R hR y n a ha (1 / 2) (s / 3) (by norm_num) (by norm_num) (by linarith)
    (by linarith) (by linarith) g hg hfin' z hz0 u' hsol htr
  rw [hinter, hgrad] at h
  set lam := lowerEllipticity (s / 3) (.finite 1) R y n a with hlamdef
  set Lam := upperEllipticity (1 / 2) (.finite 1) R y n a with hLamdef
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have h1adm : (Ch02.MultiscaleExponent.finite 1).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  have hlam : 0 < lam := by
    rw [hlamdef, lowerEllipticity_eq hF]
    exact Ch02.lambdaSq_pos _ _ (by linarith) h1adm
  have hLam : 0 ≤ Lam := by
    rw [hLamdef, upperEllipticity_eq hF]
    exact Ch02.LambdaSq_nonneg _ _ (by norm_num) h1adm
  set P : ℝ := 4 * (1 + E) ^ 2 with hPdef
  have hP : 1 ≤ P := by
    rw [hPdef]
    nlinarith only [hE0]
  have hP1 : σ⁻¹ * Lam ≤ P := by
    have h' := LocalStability.ellipticity_le_of_homogErrorS (r := s / 8) (τ := 1 / 2) (q := 1)
      (by linarith) hσ (.inr ⟨rfl, by linarith⟩) R y n a
    have h0 : 0 ≤ σ * (lowerEllipticity (1 / 2) (.finite 1) R y n a)⁻¹ := by
      rw [lowerEllipticity_eq hF]
      exact mul_nonneg hσ.le (inv_nonneg.2 (Ch02.lambdaSq_pos _ _ (by norm_num) h1adm).le)
    linarith only [h', h0]
  have hP2 : σ * lam⁻¹ ≤ P := by
    have h' := LocalStability.ellipticity_le_of_homogErrorS (r := s / 8) (τ := s / 3) (q := 1)
      (by linarith) hσ (.inr ⟨rfl, by linarith⟩) R y n a
    have h0 : 0 ≤ σ⁻¹ * upperEllipticity (s / 3) (.finite 1) R y n a := by
      rw [upperEllipticity_eq hF]
      exact mul_nonneg (inv_nonneg.2 hσ.le) (Ch02.LambdaSq_nonneg _ _ (by linarith) h1adm)
    linarith only [h', h0]
  -- the numerical factors
  set α : ℝ := (1 - s / 3) / (1 - 1 / 2 - s / 3) with hα
  have hden : 11 / 24 ≤ 1 - 1 / 2 - s / 3 := by linarith
  have hden0 : 0 < 1 - 1 / 2 - s / 3 := by linarith
  have hα1 : 1 ≤ α := by
    rw [hα, le_div_iff₀ hden0]
    linarith
  have hα6 : 2 * α + 1 ≤ 6 := by
    have : α ≤ 5 / 2 := by
      rw [hα, div_le_iff₀ hden0]
      linarith
    linarith only [this]
  have hpre : (C₁ / (1 - 1 / 2 - s / 3)) ^ (2 + 4 * (1 / 2) / (1 - 1 / 2 - s / 3)) ≤ A := by
    have hbase : C₁ / (1 - 1 / 2 - s / 3) ≤ max 1 (24 / 11 * C₁) := by
      refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ hden0]
      nlinarith only [hC₁, hden]
    have hexp : 2 + 4 * (1 / 2) / (1 - 1 / 2 - s / 3) ≤ 2 + 48 / 11 := by
      have : 4 * (1 / 2) / (1 - 1 / 2 - s / 3) ≤ 48 / 11 := by
        rw [div_le_iff₀ hden0]
        linarith
      linarith only [this]
    exact (Real.rpow_le_rpow (div_nonneg hC₁.le hden0.le) hbase
      (add_nonneg zero_le_two (div_nonneg (by norm_num) hden0.le))).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hexp)
  have hsq : (3 : ℝ) ^ (-2 * (n : ℝ)) * volumeAverage V (fun p ↦ u'.toFun p ^ 2) = M ^ 2 := by
    have h0 : 0 ≤ volumeAverage V fun p ↦ (u.toFun p - volumeAverage V u.toFun) ^ 2 :=
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h1 : (fun p ↦ u'.toFun p ^ 2) =
        fun p ↦ (u.toFun p - volumeAverage V u.toFun) ^ 2 := funext fun p ↦ by
      rw [sub_eq_add_neg]
      rfl
    have h2 : (3 : ℝ) ^ (-2 * (n : ℝ)) = ((3 : ℝ) ^ (-n)) ^ 2 := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast three_pos.le]
      push_cast
      ring_nf
    rw [h1, h2, hM, cubeOscillation, normalizedL2On, mul_pow, Real.sq_sqrt h0]
  set G := (3 : ℝ) ^ (2 * (s / 3) * n) * (fracSeminorm (2 * (s / 3)) V g).toReal with hG
  have hG0 : 0 ≤ G := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  have hGH : G ≤ CI * H := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hfrac
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hCI.le
      (Real.rpow_nonneg three_pos.le _)), show s - 2 * (s / 3) = s / 3 by ring] at h1
    have h3 : (3 : ℝ) ^ (2 * (s / 3) * n) * (3 : ℝ) ^ (s / 3 * n) = (3 : ℝ) ^ (s * n) := by
      rw [← Real.rpow_add three_pos]
      congr 1
      ring
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg three_pos.le _)).trans_eq ?_
    rw [hH, ← h3]
    ring
  have hcoef : (1 - 2 * (s / 3))⁻¹ * (s / 3) ^ (-11 : ℝ) * lam⁻¹ * G ^ 2 ≤
      K * lam⁻¹ * H ^ 2 := by
    have h1 : (1 - 2 * (s / 3))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have h2 : G ^ 2 ≤ CI ^ 2 * H ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hG0 hGH 2
    have h3 : 0 ≤ (s / 3) ^ (-11 : ℝ) := Real.rpow_nonneg (by linarith) _
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h3)
      (inv_nonneg.2 hlam.le)) h2 (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two h3)
      (inv_nonneg.2 hlam.le))).trans_eq ?_
    rw [hK]
    ring
  have henergy : volumeAverage (rotCube R x (n - 2))
        (fun p ↦ vecDot (u.grad p) (matVecMul (a p) (u.grad p))) ≤
      A * 4 ^ 6 * (1 + K) * (σ * ((1 + E) ^ 6 * (M + σ⁻¹ * H)) ^ 2) := by
    rw [mul_assoc lam, show (volumeAverage (rotCube R y n) fun p ↦ u'.toFun p ^ 2) =
      volumeAverage V (fun p ↦ u'.toFun p ^ 2) from rfl, hsq] at h
    have hX0 : 0 ≤ (Lam / lam) ^ α := Real.rpow_nonneg (div_nonneg hLam hlam.le) _
    have hY0 : 0 ≤ lam * M ^ 2 + K * lam⁻¹ * H ^ 2 :=
      add_nonneg (mul_nonneg hlam.le (sq_nonneg _))
        (mul_nonneg (mul_nonneg hK0 (inv_nonneg.2 hlam.le)) (sq_nonneg _))
    have h1 := h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hpre hX0)
      (add_le_add le_rfl hcoef) (add_nonneg (mul_nonneg hlam.le (sq_nonneg _))
        (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 (by linarith))
          (Real.rpow_nonneg (by linarith) _)) (inv_nonneg.2 hlam.le)) (sq_nonneg _)))
      (mul_nonneg hA0.le hX0))
    rw [mul_assoc A] at h1
    refine h1.trans ?_
    have h2 := ratio_le (M := M) (H := H) hlam hLam hσ hP1 hP2 hP hα1 hα6 hK0
    have h3 : σ * M ^ 2 + K * σ⁻¹ * H ^ 2 ≤ (1 + K) * (σ * (M + σ⁻¹ * H) ^ 2) := by
      have h4 : σ * (σ⁻¹ * H) ^ 2 = σ⁻¹ * H ^ 2 := by field_simp
      have h5 : M ^ 2 + (σ⁻¹ * H) ^ 2 ≤ (M + σ⁻¹ * H) ^ 2 := by
        have : 0 ≤ M * (σ⁻¹ * H) := mul_nonneg hM0 (mul_nonneg (inv_nonneg.2 hσ.le) hH0)
        linear_combination (2 : ℝ) * this
      have h6 := mul_le_mul_of_nonneg_left h5 hσ.le
      rw [mul_add, h4] at h6
      have h7 : 0 ≤ K * (σ * M ^ 2) := mul_nonneg hK0 (mul_nonneg hσ.le (sq_nonneg _))
      have h8 : 0 ≤ σ⁻¹ * H ^ 2 := mul_nonneg (inv_nonneg.2 hσ.le) (sq_nonneg _)
      linear_combination mul_le_mul_of_nonneg_left h6 (add_nonneg zero_le_one hK0) + h7 + h8
    have h9 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
      (pow_nonneg (le_trans zero_le_one hP) 6))) hA0.le
    refine h9.trans_eq ?_
    rw [hPdef]
    ring
  have hasx : ∀ᵐ p ∂volume.restrict (rotCube R x (n - 2)), symmPart (a p) = ν • (1 : Mat d) :=
    ae_restrict_of_ae_restrict_of_subset hsubV has
  rw [← compare_sqrt_energy hν.le hasx]
  have hfinal := Real.sqrt_le_sqrt henergy
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hσ.le, Real.sqrt_sq
    (mul_nonneg (by positivity) (add_nonneg hM0 (mul_nonneg (inv_nonneg.2 hσ.le) hH0)))]
    at hfinal
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ)]
  refine hfinal.trans_eq ?_
  ring

end AnomalousScaling
