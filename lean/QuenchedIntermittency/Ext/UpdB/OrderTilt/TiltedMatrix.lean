module

public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Truncation
import AnomalousScaling.Fresh.Fresh.Geometry
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Shell.MeanValue
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Entropy
import QuenchedIntermittency.Ext.UpdB.OrderTilt.LogMGF
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Symmetry
import QuenchedIntermittency.Ext.UpdB.Strain.Moments

/-! # The tilted strain matrix

Section 11, Step 1(ii). Under the exponential tilt by `K 𝖷^{(r)}`, the mean of the one-shell matrix
of a large cube is, on the inner cube `□_{-J}`, within `C (1 + K) (3^{-dr/2} + (1 + J) 3^{-J})` of
the tilted strain matrix `c*^{1/2} Λ_r'(K) diag(1, -1/(d-1), …, -1/(d-1))`. The entropy inequality
keeps the dependence on `K` linear.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian AnomalousScaling.TwoLevel
open scoped ENNReal Real

namespace QuenchedIntermittency.OrderTilt

variable {d : ℕ} [NeZero d]

/-- The tilted strain matrix `𝐃^{(K)} = c*^{1/2} v diag(1, -1/(d-1), …, -1/(d-1))` of Section 11,
Step 1(ii), as a function of the tilted mean `v = Λ_r'(K)` of the truncated strain. -/
@[expose] noncomputable def tiltedStrainMatrix (d : ℕ) [NeZero d] (cstar v : ℝ) : Mat d :=
  Matrix.diagonal fun a ↦ Real.sqrt cstar * v * (if a = 0 then 1 else -(1 / ((d : ℝ) - 1)))

omit [NeZero d] in
private theorem psi2Norm_entry_le (M : ABKModel d) {F : ShellField d → Mat d}
    (hF : ∀ a b, Measurable fun j ↦ F j a b) {τ : ℝ}
    (h : psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm (F (ω 0))) M.P.toMeasure ≤
      ENNReal.ofReal τ) (a b : Fin d) :
    psi2Norm (fun j ↦ F j a b) (ShellField.zeroShellLaw M.P).toMeasure ≤ ENNReal.ofReal τ := by
  have h0 : Measurable (fun ω : ℤ → ShellField d ↦ ω 0) := measurable_pi_apply 0
  change psi2Norm (fun j ↦ F j a b) (M.P.toMeasure.map fun ω ↦ ω 0) ≤ _
  rw [psi2Norm_map h0 (hF a b)]
  refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans h
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
  exact abs_entry_le_matrixOperatorNorm (F (ω 0)) a b

/-- On the inner cube, the tilted mean of the one-shell matrix of `□_L` is close to the tilted
strain matrix, with an error linear in `1 + K`. -/
theorem exists_tiltedMatrix_error (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ProbabilityMeasure (ShellField d)), IsModelZeroShellLaw cstar ρ →
      ∀ (r : ℕ) (K : ℝ), 0 ≤ K →
      let X := truncatedStrain (d := d) cstar r
      let ν := ρ.toMeasure.tilted fun j ↦ K * X j
      ∀ (L J : ℤ), (r : ℤ) + 1 ≤ L → 0 ≤ J → ∀ y ∈ cube (0 : Vec d) (-J), ∀ a b : Fin d,
        Integrable (fun j ↦ oneShellMatrix (cube_isDomain (0 : Vec d) L) j y a b) ν ∧
        |∫ j, oneShellMatrix (cube_isDomain (0 : Vec d) L) j y a b ∂ν -
          tiltedStrainMatrix d cstar (deriv (cgf X ρ.toMeasure) K) a b| ≤
          C * (1 + K) * ((3 : ℝ) ^ (-((d : ℝ) * r / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) := by
  obtain ⟨β, hβ, hpsi⟩ := exists_psi2Norm_truncatedStrain_le d cstar hcstar
  obtain ⟨A, hA, hcube⟩ := exists_psi2Norm_oneShellMatrix_le d
  obtain ⟨B, hB, hinc⟩ := exists_psi2Norm_oneShellMatrix_sub_le d
  obtain ⟨D, hD, hsub⟩ := exists_psi2Norm_oneShellMatrix_sub_trace_le d
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  let c := 1 + 2 * β ^ 2
  have hc : 0 < c := by positivity
  refine ⟨c * (B * (2 * d) + 2 * D), by positivity, ?_⟩
  intro ρ hρ r K hK X ν L J hL hJ y hy a b
  obtain ⟨M, hM, -, rfl⟩ := hρ.2
  let ρ := ShellField.zeroShellLaw M.P
  have hs : IdentDistrib X (fun j ↦ -X j) ρ.toMeasure ρ.toMeasure :=
    identDistrib_truncatedStrain_neg M cstar r
  have hXb := ((hpsi M M.gamma hM).2 r).1
  have hint (K : ℝ) := mem_interior_integrableExpSet hs.aemeasurable_fst hβ.le hXb K
  have hent {Y : ShellField d → ℝ} (hY : Measurable Y) {τ : ℝ} (hτ : 0 < τ)
      (h : psi2Norm Y ρ.toMeasure ≤ ENNReal.ofReal τ) :
      Integrable Y ν ∧ |∫ j, Y j ∂ν| ≤ c * (1 + K) * τ := by
    obtain ⟨h₁, h₂⟩ := integral_abs_tilted_le hs hβ hXb hY.aemeasurable hτ h hK
    exact ⟨h₁, abs_integral_le_integral_abs.trans h₂⟩
  have hr : (0 : ℝ) < 3 ^ r := by positivity
  have hU := isDomain_oneShellBall (0 : Vec d) hr
  have hV := cube_isDomain (0 : Vec d) L
  have hz (i : ℤ) : (0 : Vec d) ∈ cube (0 : Vec d) i := by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, norm_zero]
    positivity
  have hUV : euclideanBall (0 : Vec d) (3 ^ r) ⊆ cube 0 L := fun x hx ↦ by
    have hm := euclideanBall_subset_metricBall hr hx
    rw [Metric.mem_ball, dist_zero_right] at hm
    rw [mem_cube_iff_norm_sub_lt, sub_zero]
    have h1 : (3 : ℝ) ^ ((r : ℤ) + 1) ≤ 3 ^ L := zpow_le_zpow_right₀ (by norm_num) hL
    rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one] at h1
    linarith only [hm, h1, hr]
  have hyL : y ∈ cube (0 : Vec d) L := chainA_cube_subset (0 : Vec d) (by omega) hy
  let ΨB (j : ShellField d) := oneShellMatrix hU j 0
  let Ψ (x : Vec d) (j : ShellField d) := oneShellMatrix hV j x
  have mB (a b : Fin d) : Measurable fun j ↦ ΨB j a b :=
    measurable_oneShellMatrix hU (center_mem_euclideanBall 0 hr) a b
  have m0 (a b : Fin d) : Measurable fun j ↦ Ψ 0 j a b := measurable_oneShellMatrix hV (hz L) a b
  have my (a b : Fin d) : Measurable fun j ↦ Ψ y j a b := measurable_oneShellMatrix hV hyL a b
  set t := (3 : ℝ) ^ (-((d : ℝ) * r / 2)) with ht
  set s := (1 + (J : ℝ)) * (3 : ℝ) ^ (-J) with hsdef
  have ht0 : 0 < t := by positivity
  have hs0 : 0 < s := mul_pos (by have : (0 : ℝ) ≤ J := by exact_mod_cast hJ
                                  positivity) (by positivity)
  have hpow : ((3 : ℝ) ^ (0 : ℤ) / 3 ^ r) ^ ((d : ℝ) / 2) = t := by
    rw [ht, zpow_zero, one_div, Real.inv_rpow hr.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have hγ : (3 : ℝ) ^ (M.gamma * ((0 : ℤ) : ℝ)) = 1 := by
    rw [Int.cast_zero, mul_zero, Real.rpow_zero]
  have hBL := hsub M M.gamma cstar hM 0 _ _ hU hV hUV 0 (center_mem_euclideanBall 0 hr) _ hr
    subset_rfl
  rw [hγ, hpow, mul_one] at hBL
  -- the ball and the cube at the centre
  have e₁ (a b : Fin d) := hent ((mB a b).sub (m0 a b)) (mul_pos hD ht0)
    (psi2Norm_entry_le M (F := fun j ↦ ΨB j - Ψ 0 j) (fun a b ↦ (mB a b).sub (m0 a b))
      (le_self_add.trans hBL) a b)
  -- the trace on the ball
  have mT : Measurable fun j ↦ Matrix.trace (ΨB j) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.measurable_fun_sum _ fun a _ ↦ mB a a
  have e₂ := hent mT (mul_pos hD ht0) (by
    have h0 : Measurable (fun ω : ℤ → ShellField d ↦ ω 0) := measurable_pi_apply 0
    change psi2Norm _ (M.P.toMeasure.map fun ω ↦ ω 0) ≤ _
    rw [psi2Norm_map h0 mT]
    exact le_add_self.trans hBL)
  -- the increment on the cube
  have hside : y ∈ sideCube (0 : Vec d) ((3 : ℝ) ^ (-J)) := compare_mem_cube.mp hy
  have hmod := shellModulus_sideCube_le (k := 0) (L := -J) (Nat.pos_of_ne_zero (NeZero.ne d))
    (zpow_pos three_pos _) le_rfl (by omega) hside
  rw [show euclideanDist y (0 : Vec d) = Real.sqrt (vecNormSq (y - 0)) from rfl] at hmod
  have hinc' := hinc M M.gamma cstar hM 0 L 0 y hyL 0 (hz L)
  have e₃ (a b : Fin d) := hent ((my a b).sub (m0 a b)) (τ := B * (2 * d) * s) (by positivity)
    (psi2Norm_entry_le M (F := fun j ↦ Ψ y j - Ψ 0 j) (fun a b ↦ (my a b).sub (m0 a b))
      (hinc'.trans (ENNReal.ofReal_le_ofReal (by
        rw [hγ, mul_one, mul_assoc, mul_assoc B]
        refine mul_le_mul_of_nonneg_left (le_trans (by simpa only [zpow_zero, div_one, one_div] using hmod)
          (le_of_eq ?_)) hB.le
        rw [hsdef]
        simp only [zero_sub, neg_neg]
        ring_nf))) a b)
  have i₀ (a b : Fin d) : Integrable (fun j ↦ Ψ 0 j a b) ν :=
    (hent (m0 a b) hA (psi2Norm_entry_le M m0
      ((hcube M M.gamma cstar hM 0 L 0 0 (hz L)).trans_eq (by rw [hγ, mul_one])) a b)).1
  have iy : Integrable (fun j ↦ Ψ y j a b) ν :=
    ((e₃ a b).1.add (i₀ a b)).congr (.of_forall fun j ↦ sub_add_cancel _ _)
  have iB (a b : Fin d) : Integrable (fun j ↦ ΨB j a b) ν :=
    ((e₁ a b).1.add (i₀ a b)).congr (.of_forall fun j ↦ sub_add_cancel _ _)
  -- the mean over the ball
  obtain ⟨hoff, hdiag⟩ := integral_tilted_ballMatrix_eq cstar ρ hρ r K
  have hsq : Real.sqrt cstar * cstar ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hcstar, add_neg_cancel, Real.rpow_zero]
  have hv : Real.sqrt cstar * deriv (cgf X ρ.toMeasure) K = ∫ j, ΨB j 0 0 ∂ν := by
    rw [← integral_tilted_mul_self (hint K), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun j ↦ ?_)
    change Real.sqrt cstar * (cstar ^ (-(1 / 2 : ℝ)) * ΨB j 0 0) = _
    rw [← mul_assoc, hsq, one_mul]
  have hball : |∫ j, ΨB j a b ∂ν - tiltedStrainMatrix d cstar (deriv (cgf X ρ.toMeasure) K) a b| ≤
      c * (1 + K) * (D * t) := by
    have hpos : 0 ≤ c * (1 + K) * (D * t) := by positivity
    rw [tiltedStrainMatrix, hv]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
      by_cases ha : a = 0
      · subst ha
        rw [ite_eq_left rfl, mul_one, sub_self, abs_zero]
        exact hpos
      · rw [ite_eq_right ha]
        have hd2 : (2 : ℝ) ≤ d := by
          have h1 := a.isLt
          have h2 : a.val ≠ 0 := fun h ↦ ha (Fin.ext (by simpa using h))
          exact_mod_cast (by omega : 2 ≤ d)
        have hsum (i : Fin d) (hi : i ∈ Finset.univ.erase 0) :
            ∫ j, ΨB j i i ∂ν = ∫ j, ΨB j a a ∂ν := hdiag i a (Finset.ne_of_mem_erase hi) ha
        have htr : ∫ j, Matrix.trace (ΨB j) ∂ν =
            ∫ j, ΨB j 0 0 ∂ν + ((d : ℝ) - 1) * ∫ j, ΨB j a a ∂ν := by
          simp only [Matrix.trace, Matrix.diag_apply]
          rw [integral_finsetSum _ fun i _ ↦ iB i i,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)),
            Finset.sum_congr rfl hsum,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred (Nat.pos_of_ne_zero (NeZero.ne d))]
        have hd1 : (0 : ℝ) < d - 1 := by linarith only [hd2]
        have heq : ∫ j, ΨB j a a ∂ν - (∫ j, ΨB j 0 0 ∂ν) * -(1 / ((d : ℝ) - 1)) =
            (∫ j, Matrix.trace (ΨB j) ∂ν) / (d - 1) := by
          rw [htr]
          field_simp
          ring
        rw [heq, abs_div, abs_of_pos hd1]
        exact (div_le_self (abs_nonneg _) (by linarith only [hd2])).trans e₂.2
    · rw [Matrix.diagonal_apply_ne _ hab, sub_zero, show ∫ j, ΨB j a b ∂ν = 0 from hoff a b hab,
        abs_zero]
      exact hpos
  refine ⟨iy, ?_⟩
  have h₁ := (e₁ a b).2
  have h₃ := (e₃ a b).2
  have s₁ : ∫ j, ((fun j ↦ ΨB j a b) - fun j ↦ Ψ 0 j a b) j ∂ν =
      ∫ j, ΨB j a b ∂ν - ∫ j, Ψ 0 j a b ∂ν := integral_sub (iB a b) (i₀ a b)
  have s₃ : ∫ j, ((fun j ↦ Ψ y j a b) - fun j ↦ Ψ 0 j a b) j ∂ν =
      ∫ j, Ψ y j a b ∂ν - ∫ j, Ψ 0 j a b ∂ν := integral_sub iy (i₀ a b)
  rw [s₁] at h₁
  rw [s₃] at h₃
  have hfin : c * (1 + K) * (B * (2 * d) * s) + c * (1 + K) * (D * t) + c * (1 + K) * (D * t) ≤
      c * (B * (2 * d) + 2 * D) * (1 + K) * (t + s) := by
    have h0 : 0 ≤ c * (1 + K) * (B * (2 * d) * t + 2 * D * s) := by positivity
    linarith only [h0]
  rw [abs_le] at h₁ h₃ hball ⊢
  exact ⟨by linarith only [h₁.2, h₃.1, hball.1, hfin], by
    linarith only [h₁.1, h₃.2, hball.2, hfin]⟩

end QuenchedIntermittency.OrderTilt
