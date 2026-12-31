module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.HomogDet2.FracFromGrad
import AnomalousScaling.Prelim.HomogDet2.FracSeminorm

/-!
# The solution bounds of one cube (`l.fo.shell`(c))

AZ Lemma `l.fo.shell`(c) (`sections/13-first-order.tex:75-83`): if `-∇·η∇φ = ∇·g` in a cube
`Q = x + □_l`, then `M(Q;φ) + 3^{(s-1)l} 𝔥_s(φ;Q) + 3^{-sl} [∇φ]_{B^{-s}_{2,2}(Q)}` is at most
`C (1 + ε(Q;η)) 𝖾(Q;φ) + C (1 + ε(Q;η))² 𝖿(Q;g)`. The first two terms are `foOsc`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (MultiscaleExponent lambdaSq_pos)
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open Homogenization.Book.Ch02 (vecNorm vecNorm_sq_eq_vecNormSq)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `3^{-ul} [F]_{B^{-u}_{2,2}} ≤ 3^{-tl} [F]_{B^{-t}_{2,2}}` for `t ≤ u` (`13:83`). -/
private theorem foShell_besovNeg_le {t u : ℝ} (htu : t ≤ u) (R : Mat d) (x : Vec d) (l : ℤ)
    (F : Vec d → Vec d) :
    besovNegSeminorm u R x l F ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((u - t) * l)) * besovNegSeminorm t R x l F := by
  have e : ENNReal.ofReal ((3 : ℝ) ^ ((u - t) * l)) =
      ENNReal.ofReal ((3 : ℝ) ^ (2 * (u - t) * l)) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos three_pos _),
      ← Real.rpow_mul zero_le_three]
    congr 2
    ring
  rw [besovNegSeminorm, besovNegSeminorm, e,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.tsum_mul_left]
  refine ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n ↦ ?_) (by norm_num)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _),
    ← Real.rpow_add three_pos]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)) le_rfl
  push_cast
  nlinarith only [mul_nonneg (sub_nonneg.2 htu) (Nat.cast_nonneg (α := ℝ) n)]

/-- **`l.fo.shell`(c)** (`13:75-83`). -/
theorem fo_shell_solution (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (l : ℤ) (η : CoeffField d),
      IsUniformlyElliptic (cube x l) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube x l), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d, MemVectorL2 (cube x l) g →
        fracSeminorm s (cube x l) g ≠ ∞ →
      ∀ φ : H1Function (cube x l), IsDivFormWeakSolutionOn η (cube x l) φ g →
        foOsc s x l φ.toFun +
            ENNReal.ofReal ((3 : ℝ) ^ (-(s * l))) * besovNegSeminorm s 1 x l φ.grad ≤
          ENNReal.ofReal
            (C * (1 + foError (s / 8) σ x l η) * foEnergy σ ν (cube x l) φ.grad +
              C * (1 + foError (s / 8) σ x l η) ^ 2 * foForcing σ s x l g) := by
  obtain ⟨C1, hC1, hpoin⟩ := exists_coarsePoincare_forced_rotCube d
  obtain ⟨C2, hC2, hfrac⟩ := exists_fracSeminorm_le_besovNegSeminorm_grad d (t := s)
    (σ := 2 * s) hs (by linarith only [hs]) (by linarith only [hs4])
  obtain ⟨C3, hC3, hosc⟩ := exists_cubeOscillation_le_fracSeminorm d
  set A : ℝ := (C3 + 1) * C2 + 1 with hA
  set B : ℝ := C1 * s ^ (-(3 / 2) : ℝ) * 2 + C1 * s ^ (-3 : ℝ) * 2 with hB
  have hs32 : 0 < s ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hs _
  have hs3 : 0 < s ^ (-3 : ℝ) := Real.rpow_pos_of_pos hs _
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  refine ⟨A * B, mul_pos hA0 hB0, fun x l η hη ν hν hsymm σ hσ g hg hfin φ hφ ↦ ?_⟩
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hrot : rotCube (1 : Mat d) x l = cube x l := compare_rotCube_one x l
  set ε := foError (s / 8) σ x l η with hε
  set e := foEnergy σ ν (cube x l) φ.grad with he
  set f := foForcing σ s x l g with hf
  have hε0 : 0 ≤ ε := foError_nonneg (by linarith only [hs]) σ x l η
  have he0 : 0 ≤ e := foEnergy_nonneg _ _ _ _
  have hf0 : 0 ≤ f := foForcing_nonneg hσ.le _ _ _ _
  set X : ℝ := B * ((1 + ε) * e + (1 + ε) ^ 2 * f) with hX
  have hX0 : 0 ≤ X := by positivity
  -- the negative seminorm, by (2.79) and `(e.fo.ell)`
  have hN : besovNegSeminorm s 1 x l φ.grad ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * l) * X) := by
    have key : ∀ U : Set (Vec d), U = rotCube 1 x l → IsUniformlyElliptic U η →
        MemVectorL2 U g → fracSeminorm s U g ≠ ∞ → ∀ u : H1Function U,
        IsDivFormWeakSolutionOn η U u g → u.grad = φ.grad →
        besovNegSeminorm s 1 x l φ.grad ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * l) *
          (C1 * s ^ (-(3 / 2) : ℝ) *
              lowerEllipticity (s / 2) (.finite 2) 1 x l η ^ (-(1 / 2) : ℝ) *
              Real.sqrt (volumeAverage U
                fun z ↦ vecDot (u.grad z) (matVecMul (η z) (u.grad z))) +
            C1 * s ^ (-3 : ℝ) * (lowerEllipticity (s / 2) (.finite 2) 1 x l η)⁻¹ *
              ((3 : ℝ) ^ (s * l) * (fracSeminorm s U g).toReal))) := by
      rintro U rfl hU hgU hfinU u hu hgrad
      rw [← hgrad]
      exact (hpoin 1 h1 x l η hU s hs (by linarith only [hs4]) g hgU hfinU u hu).1
    have h := key (cube x l) hrot.symm hη hg hfin φ hφ rfl
    rw [compare_sqrt_energy hν.le hsymm] at h
    refine h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_three _)))
    set lam := lowerEllipticity (s / 2) (.finite 2) 1 x l η with hlam
    have hlam0 : 0 < lam := by
      obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull h1 (x := x) (l := l) (a := η)
        (by rwa [hrot])
      rw [hlam, lowerEllipticity_eq hF]
      exact lambdaSq_pos _ _ (by linarith only [hs])
        (by norm_num [MultiscaleExponent.IsAdmissible])
    have hell : σ * lam⁻¹ ≤ 2 * (1 + ε) ^ 2 := fo_ell hη hσ hs
    have hhalf : lam ^ (-(1 / 2) : ℝ) * (Real.sqrt σ) ≤ 2 * (1 + ε) := by
      rw [Real.rpow_neg hlam0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
        ← Real.sqrt_mul (inv_nonneg.2 hlam0.le), mul_comm lam⁻¹, Real.sqrt_le_left (by positivity)]
      refine hell.trans ?_
      nlinarith only [sq_nonneg (1 + ε)]
    have hsσ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
    have hE : lam ^ (-(1 / 2) : ℝ) *
          (Real.sqrt ν * normalizedL2On (cube x l) fun y ↦ vecNorm (φ.grad y)) ≤
        2 * (1 + ε) * e := by
      have e1 : (Real.sqrt ν * normalizedL2On (cube x l) fun y ↦ vecNorm (φ.grad y)) =
          Real.sqrt σ * e := by
        rw [he, foEnergy, mul_inv_cancel_left₀ hsσ.ne']
      rw [e1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hhalf he0
    have hF : lam⁻¹ * ((3 : ℝ) ^ (s * l) * (fracSeminorm s (cube x l) g).toReal) ≤
        2 * (1 + ε) ^ 2 * f := by
      have e1 : (3 : ℝ) ^ (s * l) * (fracSeminorm s (cube x l) g).toReal = σ * f := by
        rw [hf, foForcing, mul_inv_cancel_left₀ hσ.ne']
      rw [e1, ← mul_assoc, mul_comm lam⁻¹]
      exact mul_le_mul_of_nonneg_right hell hf0
    simp only [normalizedL2On, vecNorm_sq_eq_vecNormSq] at hE
    have h1' := mul_le_mul_of_nonneg_left hE (mul_pos hC1 hs32).le
    have h2' := mul_le_mul_of_nonneg_left hF (mul_pos hC1 hs3).le
    rw [← mul_assoc] at h1' h2'
    refine (add_le_add h1' h2').trans ?_
    have n1 : 0 ≤ C1 * s ^ (-(3 / 2) : ℝ) * ((1 + ε) ^ 2 * f) := by positivity
    have n2 : 0 ≤ C1 * s ^ (-3 : ℝ) * ((1 + ε) * e) := by positivity
    rw [hX, hB]
    linarith only [n1, n2]
  set N := besovNegSeminorm s 1 x l φ.grad with hNdef
  -- the three terms are bounded by the negative seminorm
  have h3 : ∀ a : ℝ, 0 < (3 : ℝ) ^ a := Real.rpow_pos_of_pos three_pos
  have hlast : ENNReal.ofReal ((3 : ℝ) ^ (-(s * l))) * N ≤ ENNReal.ofReal X := by
    refine (mul_le_mul' le_rfl hN).trans_eq ?_
    rw [← ENNReal.ofReal_mul (h3 _).le, ← mul_assoc, ← Real.rpow_add three_pos, neg_add_cancel,
      Real.rpow_zero, one_mul]
  have hh : ENNReal.ofReal ((3 : ℝ) ^ ((s - 1) * l)) *
        fracSeminorm s (cube x l) (fun y ↦ Pi.single 0 (φ.toFun y)) ≤
      ENNReal.ofReal (C2 * X) := by
    have key : ∀ U : Set (Vec d), U = rotCube 1 x l → ∀ u : H1Function U,
        u.grad = φ.grad → u.toFun = φ.toFun →
        fracSeminorm s U (fun y ↦ Pi.single 0 (φ.toFun y)) ≤
          ENNReal.ofReal (C2 * (3 : ℝ) ^ ((2 * s - s) * l)) *
            besovNegSeminorm (1 - 2 * s) 1 x l φ.grad := by
      rintro U rfl u hgrad hfun
      rw [← hgrad, ← hfun]
      exact hfrac 1 h1 x l u
    have h := (key (cube x l) hrot.symm φ rfl rfl).trans (mul_le_mul' le_rfl
      (foShell_besovNeg_le (t := s) (u := 1 - 2 * s) (by linarith only [hs4]) 1 x l φ.grad))
    refine (mul_le_mul' le_rfl h).trans ?_
    rw [← hNdef]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hN))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (h3 _).le, ← ENNReal.ofReal_mul (mul_nonneg hC2.le (h3 _).le),
      ← ENNReal.ofReal_mul (h3 _).le]
    congr 1
    have e1 : (3 : ℝ) ^ ((s - 1) * l) * (3 : ℝ) ^ ((2 * s - s) * l) *
        (3 : ℝ) ^ ((1 - 2 * s - s) * l) * (3 : ℝ) ^ (s * l) = 1 := by
      rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
      refine (congrArg _ ?_).trans (Real.rpow_zero 3)
      ring
    linear_combination (C2 * X) * e1
  have hM : ENNReal.ofReal (cubeOscillation (cube x l) l φ.toFun) ≤
      ENNReal.ofReal (C3 * (C2 * X)) := by
    have h := hosc 1 h1 x l s hs.le (by linarith only [hs4]) φ.toFun (by rw [hrot]; exact φ.memL2)
    rw [hrot, ENNReal.ofReal_mul hC3.le, mul_assoc] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (p := C3) hC3.le]
    exact mul_le_mul' le_rfl hh
  refine (add_le_add (add_le_add hM hh) hlast).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hX0]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hX, hA]
  ring

end AnomalousScaling.FirstOrder
