module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.lagFlatness

import IntermittentField.Exponents.Dimension.Sphere
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import LagrangianIntermittency.Frozen.lagStructureFn_moments
import LagrangianIntermittency.Frozen.lagStructureFn_two_comparable
import LagrangianIntermittency.PathMoments.Flatness.Algebra
import LagrangianIntermittency.PathMoments.Flatness.Interpolation
import LagrangianIntermittency.PathMoments.Parameters.Consequences
import LagrangianIntermittency.PathMoments.Parameters.Threshold

/-! Proof of the theorem `LagrangianIntermittency.lagFlatness_log` (Corollary 3.8,
`sections/09-path.tex:173-178`). `e.E.flatness` comes from Theorem 3.1(a), averaged over the slopes,
Theorem 3.1(b) and the height identity; the ratios use `F^L_p ≥ 1`; `e.E.near2` interpolates between
the orders `2` and `max {p, 2 + h^{−1/2}}`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open LagrangianIntermittency.PathMoments
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

/-- `e.E.flatness` at one `(ν, n, m, p)`, with `F^L_p ≥ 1`, from Theorem 3.1(a) (`htwo`), the
height identity (`hheight`) and the two bounds of Theorem 3.1(b) (`hlow`, `hhi`). -/
private theorem ljflat_main_at {d : ℕ} (hd : 2 ≤ d) {cstar γ ca C₂ c C R p h : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) {M : ABKModel d} (hM : IsShellModel M γ cstar)
    (hc0 : 0 < cstar) {n m : ℤ} (hca : 0 < ca) (hca1 : ca ≤ 1) (hC₂ : 1 ≤ C₂) (hc : 0 < c)
    (hc1 : c ≤ 1) (hC : 1 ≤ C) (hh : 0 < h) (hp : 2 ≤ p) {H : ℝ}
    (hB : 0 ≤ heightError R H)
    (hheight : |Real.log (sigmaBar M m / sigmaBar M n) - H| ≤ 1)
    (htwo : ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      ENNReal.ofReal (ca * diffusiveTime M n * sigmaBar M m) ≤ lagStructureFn M hd hγ 2 m n ξ ∧
      lagStructureFn M hd hγ 2 m n ξ ≤ ENNReal.ofReal (C₂ * diffusiveTime M n * sigmaBar M m))
    (hlow : ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H -
        C / h * growthExponent d p * heightError R H)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * lagStructureFnAvg M hd hγ p m n)
    (hhi : ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * lagStructureFnAvg M hd hγ p m n ≤
      ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H +
        C / h * growthExponent d p * heightError R H))) :
    let S := fun q ↦ lagStructureFnAvg M hd hγ q m n
    let F := lagFlatness M hd hγ p m n
    (S p ≠ ⊤ ∧ 0 < (S p).toReal) ∧ (S 2 ≠ ⊤ ∧ 0 < (S 2).toReal) ∧ 0 < F ∧ F < ⊤ ∧
      Real.log F.toReal = Real.log (S p).toReal - p / 2 * Real.log (S 2).toReal ∧
      0 ≤ Real.log F.toReal ∧
      |Real.log F.toReal - (growthExponent d p - p / 2) * H| ≤
        max C (Real.log C - Real.log c + (Real.log C₂ - Real.log ca) / 2 + 1) / h *
            growthExponent d p * heightError R H +
          max C (Real.log C - Real.log c + (Real.log C₂ - Real.log ca) / 2 + 1) * p *
            Real.log (1 + p) := by
  intro S F
  have hp0 : 0 < p := by linarith
  -- order two, averaged over the slopes
  have : IsProbabilityMeasure (sphereProb d) :=
    Dimension.isProbabilityMeasure_sphereProb (by omega)
  have heu : ∀ ξ : Dimension.USphere d,
      Book.Ch02.vecNorm (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) = 1 := fun ξ ↦ by
    simp [Book.Ch02.vecNorm]
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hσn : 0 < sigmaBar M n := (Annealed.sigmaBar M n).2
  have hratio := abs_le.1 hheight
  have hlo : Real.exp (H - 1) ≤ sigmaBar M m / sigmaBar M n :=
    (Real.le_log_iff_exp_le (div_pos hσm hσn)).1 (by linarith)
  have hup : sigmaBar M m / sigmaBar M n ≤ Real.exp (H + 1) :=
    (Real.log_le_iff_le_exp (div_pos hσm hσn)).1 (by linarith)
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (2 * n) := by positivity
  have hτ : ∀ a : ℝ, a * diffusiveTime M n * sigmaBar M m =
      a * (3 : ℝ) ^ (2 * n) * (sigmaBar M m / sigmaBar M n) := fun a ↦ by
    unfold diffusiveTime
    ring
  have h2lo : ENNReal.ofReal (ca * (3 : ℝ) ^ (2 * n) * Real.exp (H - 1)) ≤ S 2 := by
    have h1 : ∀ ξ : Dimension.USphere d,
        ENNReal.ofReal (ca * (3 : ℝ) ^ (2 * n) * Real.exp (H - 1)) ≤
          lagStructureFn M hd hγ 2 m n (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) := fun ξ ↦ by
      refine (ENNReal.ofReal_le_ofReal ?_).trans (htwo _ (heu ξ)).1
      rw [hτ]
      exact mul_le_mul_of_nonneg_left hlo (mul_pos hca h3).le
    refine le_trans ?_ (lintegral_mono h1)
    rw [lintegral_const, measure_univ, mul_one]
  have h2hi : S 2 ≤ ENNReal.ofReal (C₂ * (3 : ℝ) ^ (2 * n) * Real.exp (H + 1)) := by
    have h1 : ∀ ξ : Dimension.USphere d,
        lagStructureFn M hd hγ 2 m n (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal (C₂ * (3 : ℝ) ^ (2 * n) * Real.exp (H + 1)) := fun ξ ↦ by
      refine (htwo _ (heu ξ)).2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hτ]
      exact mul_le_mul_of_nonneg_left hup (mul_nonneg (by linarith) h3.le)
    refine (lintegral_mono h1).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hC₂0 : 0 < C₂ := by linarith
  obtain ⟨h2top, h2pos, h2l, h2u⟩ :=
    ljflat_log_bounds (mul_pos hca h3) (mul_pos hC₂0 h3) h2lo h2hi
  -- order `p`
  have hCp : 0 < C * Real.sqrt p := mul_pos (by linarith) (Real.sqrt_pos.2 hp0)
  obtain ⟨hYtop, hYpos, hYl, hYu⟩ :=
    ljflat_log_bounds (Real.rpow_pos_of_pos hc p) (Real.rpow_pos_of_pos hCp p) hlow hhi
  have h3p : (0 : ℝ) < (3 : ℝ) ^ (-(n : ℝ) * p) := by positivity
  have hptop : S p ≠ ⊤ := fun htop ↦ hYtop (by
    change _ * S p = ⊤
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 h3p).ne'])
  change 0 < (_ * S p).toReal at hYpos
  change _ ≤ Real.log (_ * S p).toReal at hYl
  change Real.log (_ * S p).toReal ≤ _ at hYu
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h3p.le] at hYpos hYl hYu
  have hppos : 0 < (S p).toReal := pos_of_mul_pos_right hYpos h3p.le
  rw [Real.log_mul h3p.ne' hppos.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hYl hYu
  rw [Real.log_rpow hc] at hYl
  rw [Real.log_rpow hCp, Real.log_mul (by linarith : C ≠ 0) (Real.sqrt_pos.2 hp0).ne',
    Real.log_sqrt hp0.le] at hYu
  rw [Real.log_mul hca.ne' h3.ne', Real.log_zpow] at h2l
  rw [Real.log_mul hC₂0.ne' h3.ne', Real.log_zpow] at h2u
  push_cast at h2l h2u
  -- the quotient
  have h2ne : S 2 ≠ 0 := fun h0 ↦ by simp [h0] at h2pos
  have hpne : S p ≠ 0 := fun h0 ↦ by simp [h0] at hppos
  have hDtop : S 2 ^ (p / 2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) h2top
  have hD0 : S 2 ^ (p / 2) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, h2ne, h2top]
  have hFpos : 0 < F := ENNReal.div_pos hpne hDtop
  have hFtop : F < ⊤ := ENNReal.div_lt_top hptop hD0
  have hlogF : Real.log F.toReal =
      Real.log (S p).toReal - p / 2 * Real.log (S 2).toReal := by
    change Real.log (S p / S 2 ^ (p / 2)).toReal = _
    rw [ENNReal.toReal_div, ← ENNReal.toReal_rpow,
      Real.log_div hppos.ne' (Real.rpow_pos_of_pos h2pos _).ne', Real.log_rpow h2pos]
  -- Jensen: `F ≥ 1`
  have hjen : S 2 ≤ S p ^ (2 / p) := by
    have h1 := ljflat_lagStructureFnAvg_interp M hd hγ hM hc0 m n (a := 0) (b := p)
      (θ := 2 / p) le_rfl hp0.le (div_nonneg zero_le_two hp0.le) ((div_le_one hp0).2 hp)
    rwa [mul_zero, zero_add, div_mul_cancel₀ _ hp0.ne', ljflat_lagStructureFnAvg_zero,
      ENNReal.one_rpow, one_mul] at h1
  have hF1 : 0 ≤ Real.log F.toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg
      (div_nonneg zero_le_two hp0.le) hptop) hjen
    rw [← ENNReal.toReal_rpow] at h1
    have h4 := mul_le_mul_of_nonneg_left (Real.log_le_log h2pos h1)
      (by linarith : (0 : ℝ) ≤ p / 2)
    rw [Real.log_rpow hppos, ← mul_assoc, div_mul_div_cancel₀ two_ne_zero, div_self hp0.ne',
      one_mul] at h4
    rw [hlogF]
    linarith
  refine ⟨⟨hptop, hppos⟩, ⟨h2top, h2pos⟩, hFpos, hFtop, hlogF, hF1, ?_⟩
  -- the error
  have hA : 0 ≤ growthExponent d p := by
    unfold growthExponent
    positivity
  have herr := ljflat_error_le (c := c) (C := C) (ca := ca) (C₂ := C₂) (p := p)
    (E := C / h * growthExponent d p * heightError R H)
    (x := -(n : ℝ) * p * Real.log 3 + Real.log (S p).toReal - growthExponent d p * H)
    (y := Real.log (S 2).toReal - 2 * n * Real.log 3 - H)
    hc hc1 hC hca hca1 hC₂ hp (by linarith) (by linarith) (by linarith) (by linarith)
  refine le_trans (le_of_eq ?_) (herr.trans (add_le_add ?_ le_rfl))
  · rw [hlogF]
    congr 1
    ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hh.le) hA) hB

/-- Corollary 3.8; see `LagrangianIntermittency.lagFlatness_log`. -/
theorem lagFlatness_log (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    (∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let H := height M.nu γ cstar m n
        let F := lagFlatness M hd hγ p m n
        0 < F ∧ F < ⊤ ∧
        |Real.log F.toReal - (growthExponent d p - p / 2) * H| ≤
          C / blockLength κ γ * growthExponent d p * heightError R H + C * p * Real.log (1 + p)) ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) → (∀ N, IsRotationInvariant (M N)) →
    (∀ N, (M N).P = (M 0).P) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ R) →
    Tendsto (fun N ↦ height (M N).nu γ cstar (m N) (n N)) atTop atTop →
      let psharp : ℝ := csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      let h : ℝ := blockLength κ γ
      let δ : ℝ → ℝ := fun r ↦ growthExponent d r - r / 2
      let H : ℕ → ℝ := fun N ↦ height (M N).nu γ cstar (m N) (n N)
      let LF : ℝ → ℕ → ℝ := fun r N ↦
        Real.log (lagFlatness (M N) hd hγ r (m N) (n N)).toReal
      (∀ p q : ℝ, 2 < p → p ≤ psharp → 2 < q → q ≤ psharp → C / h * growthExponent d q < δ q →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
          (δ p - C / h * growthExponent d p) / (δ q + C / h * growthExponent d q) - ε ≤
              LF p N / LF q N ∧
            LF p N / LF q N ≤
              (δ p + C / h * growthExponent d p) / (δ q - C / h * growthExponent d q) + ε) ∧
      ∀ p : ℝ, 2 < p → p ≤ psharp → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        LF p N / H N ≤ δ p * (1 + C / Real.sqrt h) + ε :=
  by
  obtain ⟨ca, C₂, γ₁, hca, hca1, hC₂, hγ₁, -, htwo⟩ :=
    LagrangianIntermittency.lagStructureFn_two_comparable d hd cstar hcstar
  obtain ⟨csharp, c, C, hcs, hcs1, hc, hc1, hC, hmom⟩ :=
    LagrangianIntermittency.lagStructureFn_moments d hd cstar hcstar κ hκ
  obtain ⟨γ₀, Cht, hγ₀, hht⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  set C₀ := max C (Real.log C - Real.log c + (Real.log C₂ - Real.log ca) / 2 + 1) with hC₀
  set Cf : ℝ := 1 / 2 + 3 / 2 * C₀ * (d + 3) with hCf
  have hC₀1 : 1 ≤ C₀ := hC.trans (le_max_left _ _)
  have hC₀Cf : C₀ ≤ Cf := by
    have h1 : C₀ * 1 ≤ C₀ * ((d : ℝ) + 3) :=
      mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith)
    rw [hCf]
    linarith
  refine ⟨csharp, Cf, hcs, hcs1, hC₀1.trans hC₀Cf, fun R ↦ ?_⟩
  obtain ⟨γm, hγm, -, hmom⟩ := hmom R
  obtain ⟨γR, hγR, hγR32, hpar⟩ := ljmpar_exists_threshold (κ := κ) (csharp := csharp)
    (γthr := min γ₁ (min γm γ₀)) (Creg := 1) (cloc := 1) hκ.1 hcs
    (lt_min hγ₁ (lt_min hγm hγ₀)) one_pos one_pos Cht 0 0 0 0 0 0 R
  -- the bounds at one `(ν, n, m, p)`
  have key : ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let S := fun q ↦ lagStructureFnAvg M hd hγ q m n
        let F := lagFlatness M hd hγ p m n
        let H := height M.nu γ cstar m n
        (S p ≠ ⊤ ∧ 0 < (S p).toReal) ∧ (S 2 ≠ ⊤ ∧ 0 < (S 2).toReal) ∧ 0 < F ∧ F < ⊤ ∧
          Real.log F.toReal = Real.log (S p).toReal - p / 2 * Real.log (S 2).toReal ∧
          0 ≤ Real.log F.toReal ∧
          |Real.log F.toReal - (growthExponent d p - p / 2) * H| ≤
            C₀ / blockLength κ γ * growthExponent d p * heightError R H +
              C₀ * p * Real.log (1 + p) := by
    intro γ hγ hγle M hM hRot n m hnm hR p hp hple
    obtain ⟨hthr, hCht, h4, -⟩ := hpar γ hγ.1 hγle
    simp only [le_min_iff] at hthr
    obtain ⟨hγ1', hγm', hγ0'⟩ := hthr
    have hh : (0 : ℝ) < blockLength κ γ := by linarith
    obtain ⟨-, hH, -, -, hHB, -⟩ := ljmpar_height_consequences (cstar := cstar) (γ := γ)
      (ν := M.nu) (h := blockLength κ γ) (Crow := 0) (R := R) hcstar
      ⟨hγ.1, by linarith [hγ.2]⟩ M.nu_pos.le hnm hR hh le_rfl (by linarith)
    obtain ⟨hlow, hle, hmax, -⟩ := hmom γ hγ hγm' M hM hRot n m hnm hR p hp hple
    exact ljflat_main_at hd hγ hM hcstar.1 hca hca1 hC₂ hc hc1 hC hh hp (hH.trans hHB)
      ((hht γ hγ.1 hγ0' M hM hRot n m hnm).trans hCht)
      (fun ξ hξ ↦
        have h := htwo γ hγ hγ1' M hM hRot n m hnm ξ hξ
        ⟨h.1, h.2.2⟩)
      hlow ((mul_le_mul_right hle _).trans hmax)
  have hmono : ∀ {h p R H : ℝ}, 0 < h → 2 ≤ p → 0 ≤ heightError R H →
      C₀ / h * growthExponent d p * heightError R H + C₀ * p * Real.log (1 + p) ≤
        Cf / h * growthExponent d p * heightError R H + Cf * p * Real.log (1 + p) := by
    intro h p R H hh hp hB
    have hp0 : 0 ≤ p := by linarith
    have hA : 0 ≤ growthExponent d p := by
      unfold growthExponent
      positivity
    have hL : 0 ≤ Real.log (1 + p) := Real.log_nonneg (by linarith)
    gcongr
  refine ⟨γR, hγR, hγR32, ?_, ?_⟩
  · intro γ hγ hγle M hM hRot n m hnm hR p hp hple H F
    obtain ⟨-, -, hF0, hFtop, -, -, herr⟩ := key γ hγ hγle M hM hRot n m hnm hR p hp hple
    obtain ⟨-, -, h4, -⟩ := hpar γ hγ.1 hγle
    obtain ⟨-, hH, -, -, hHB, -⟩ := ljmpar_height_consequences (cstar := cstar) (γ := γ)
      (ν := M.nu) (h := blockLength κ γ) (Crow := 0) (R := R) hcstar
      ⟨hγ.1, by linarith [hγ.2]⟩ M.nu_pos.le hnm hR (by linarith) le_rfl (by linarith)
    exact ⟨hF0, hFtop, herr.trans (hmono (by linarith) hp (hH.trans hHB))⟩
  intro γ hγ hγle M hM hRot _ m n hnm hR hHtop psharp h δ H LF
  obtain ⟨-, -, h4, -, -, -, h3, -⟩ := hpar γ hγ.1 hγle
  change 4 ≤ h at h4
  change 3 ≤ psharp at h3
  have hh : 0 < h := by linarith
  have hB : ∀ N, 0 ≤ heightError R (H N) := fun N ↦ by
    obtain ⟨-, hH, -, -, hHB, -⟩ := ljmpar_height_consequences (cstar := cstar) (γ := γ)
      (ν := (M N).nu) (h := h) (Crow := 0) (R := R) hcstar
      ⟨hγ.1, by linarith [hγ.2]⟩ (M N).nu_pos.le (hnm N) (hR N) hh le_rfl (by linarith)
    exact hH.trans hHB
  have hA : ∀ r : ℝ, 2 ≤ r → 0 ≤ growthExponent d r := fun r hr ↦ by
    have : 0 ≤ r := by linarith
    unfold growthExponent
    positivity
  have haff : ∀ (B r : ℝ), 0 ≤ B → 2 ≤ r →
      (∀ N, |LF r N - δ r * H N| ≤
        B / h * growthExponent d r * heightError R (H N) + B * r * Real.log (1 + r)) →
      ∀ N, |LF r N - δ r * H N| ≤ B / h * growthExponent d r * H N +
        (B / h * growthExponent d r * (1 / 2 * Real.log (1 + R)) +
          B * r * Real.log (1 + r)) := by
    intro B r hB hr hbound N
    have h1 : heightError R (H N) ≤ H N + 1 / 2 * Real.log (1 + R) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (div_nonneg hB hh.le) (hA r hr))
    linarith [hbound N]
  have hC₀0 : 0 ≤ C₀ := by linarith
  have hCf0 : 0 ≤ Cf := hC₀0.trans hC₀Cf
  have hbound : ∀ r : ℝ, 2 ≤ r → r ≤ psharp → ∀ N, |LF r N - δ r * H N| ≤
      C₀ / h * growthExponent d r * heightError R (H N) + C₀ * r * Real.log (1 + r) :=
    fun r hr hrp N ↦
      (key γ hγ hγle (M N) (hM N) (hRot N) (n N) (m N) (hnm N) (hR N) r hr hrp).2.2.2.2.2.2
  have hnonneg : ∀ r : ℝ, 2 ≤ r → r ≤ psharp → ∀ N, 0 ≤ LF r N := fun r hr hrp N ↦
    (key γ hγ hγle (M N) (hM N) (hRot N) (n N) (m N) (hnm N) (hR N) r hr hrp).2.2.2.2.2.1
  refine ⟨fun p q hp hpp hq hqp hδ ε hε ↦ ?_, fun p hp hpp ε hε ↦ ?_⟩
  · have hbound' : ∀ r : ℝ, 2 ≤ r → r ≤ psharp → ∀ N, |LF r N - δ r * H N| ≤
        Cf / h * growthExponent d r * heightError R (H N) + Cf * r * Real.log (1 + r) :=
      fun r hr hrp N ↦ (hbound r hr hrp N).trans
        (hmono hh hr (hB N))
    exact ljflat_eventually_ratio hHtop
      (mul_nonneg (div_nonneg hCf0 hh.le) (hA q hq.le)) hδ (hnonneg p hp.le hpp)
      (haff Cf p hCf0 hp.le (hbound' p hp.le hpp))
      (haff Cf q hCf0 hq.le (hbound' q hq.le hqp)) hε
  · set r := max p (2 + (Real.sqrt h)⁻¹) with hr
    set θ := (p - 2) / (r - 2) with hθ
    have hsq : 1 ≤ Real.sqrt h := Real.one_le_sqrt.2 (by linarith)
    have hs0 : 0 < (Real.sqrt h)⁻¹ := inv_pos.2 (by linarith)
    have hs1 : (Real.sqrt h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq
    have hr2 : 2 < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hrp : r ≤ psharp := max_le hpp (by linarith)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hpr : p ≤ r := le_max_left _ _
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hpθ : (1 - θ) * 2 + θ * r = p := by
      have : θ * (r - 2) = p - 2 := div_mul_cancel₀ _ (by linarith : r - 2 ≠ 0)
      linear_combination this
    have hle : ∀ N, LF p N ≤ θ * LF r N := fun N ↦ by
      have kp := key γ hγ hγle (M N) (hM N) (hRot N) (n N) (m N) (hnm N) (hR N) p hp.le hpp
      have kr := key γ hγ hγle (M N) (hM N) (hRot N) (n N) (m N) (hnm N) (hR N) r hr2.le hrp
      obtain ⟨⟨-, hppos⟩, ⟨h2top, h2pos⟩, -, -, hlogp, -⟩ := kp
      obtain ⟨⟨hrtop, hrpos⟩, -, -, -, hlogr, -⟩ := kr
      have h1 := ljflat_lagStructureFnAvg_interp (M N) hd hγ (hM N) hcstar.1 (m N) (n N)
        (a := 2) (b := r) (θ := θ) zero_le_two (by linarith) hθ0 hθ1
      rw [hpθ] at h1
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hθ1) h2top)
        (ENNReal.rpow_ne_top_of_nonneg hθ0 hrtop)) h1
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h2
      have h5 := Real.log_le_log hppos h2
      rw [Real.log_mul (Real.rpow_pos_of_pos h2pos _).ne' (Real.rpow_pos_of_pos hrpos _).ne',
        Real.log_rpow h2pos, Real.log_rpow hrpos] at h5
      change Real.log (lagFlatness (M N) hd hγ p (m N) (n N)).toReal ≤
        θ * Real.log (lagFlatness (M N) hd hγ r (m N) (n N)).toReal
      rw [hlogp, hlogr]
      have h6 : 1 - θ - p / 2 = -(θ * (r / 2)) := by linear_combination (1 / 2 : ℝ) * hpθ
      have h7 := congrArg (· * Real.log (lagStructureFnAvg (M N) hd hγ 2 (m N) (n N)).toReal) h6
      linear_combination h5 + h7
    set D := (growthExponent d p - p / 2) * (1 + Cf / Real.sqrt h) with hD
    have hnear : θ * (δ r + C₀ / h * growthExponent d r) ≤ D :=
      ljflat_near_two_le d hp (by linarith) hC₀0 le_rfl
    set L : ℝ := C₀ / h * growthExponent d r * (1 / 2 * Real.log (1 + R)) +
      C₀ * r * Real.log (1 + r) with hL
    filter_upwards [(hHtop.const_div_atTop (θ * L)).eventually_le_const hε,
      hHtop.eventually_gt_atTop 0] with N hN hH0
    have h1 := (abs_le.1 (haff C₀ r hC₀0 hr2.le (hbound r hr2.le hrp) N)).2
    have h2 : LF p N ≤ D * H N + θ * L := by
      refine (hle N).trans ?_
      have h3 := mul_le_mul_of_nonneg_left (show LF r N ≤
        (δ r + C₀ / h * growthExponent d r) * H N + L by linarith) hθ0
      have h4 := mul_le_mul_of_nonneg_right hnear hH0.le
      linarith
    have h3 : LF p N / H N ≤ D + θ * L / H N := by
      rw [div_le_iff₀ hH0, add_mul, div_mul_cancel₀ _ hH0.ne']
      exact h2
    exact h3.trans (add_le_add le_rfl hN)

end

end LagrangianIntermittency.Provider
