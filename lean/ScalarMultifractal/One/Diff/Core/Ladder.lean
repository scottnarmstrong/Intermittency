module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Weighted.Sigma.Independence
public import AnomalousScaling.Prelim.CountGeo.ShellSize
public import IntermittentField.Exponents.Joining.Chain.Event
public import QuenchedIntermittency.Moments.Window.Resample.Defs
public import ScalarMultifractal.One.Diff.Moments.Constants
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Maximal.Sigma
import QuenchedIntermittency.Moments.Window.Spatial.Conditioning
import ScalarMultifractal.One.Diff.Core.Annuli
import ScalarMultifractal.One.Diff.Core.ShellSizes
import ScalarMultifractal.One.Diff.Moments.Shells

/-! # The rungs of the ladder (Section 14.2, Step 4)

Source: `sections/14b-one.tex:443-451`. The rung `i_j = l + d₁ + C₀ j`, `C₀ = d₁ + 4`, of the cube
`z + □_{l-2}` has the error `E_j` of the cubes of the annulus around `z + □_{i_j}`, the sum `H̃_j` of the
sizes of the coarse shells on `z + □_{i_j+2}` and the good event `B_j = {E_j ≤ K_e, H̃_j ≤ K_h}`. Part (c):
`B_j` is measurable for `𝒢_j = 𝓕_{>i_j-d₁} ∨ 𝓕_{≤i_j-d₁}(ℝ^d ∖ (z + □_{i_j}))`, and `Z_j ≤ C (1 + K_e + K_h)³`
on `B_j`. The deterministic part of (d): a rung with `H̃_m > K_h` below a rung with `H̃_j ≤ K_h` has a
large shell between the two. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField QuenchedIntermittency.Moments
open ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- The rung `i_j = l + d₁ + (d₁ + 4) j`. -/
@[expose] def rung (l : ℤ) (d₁ : ℕ) (j : ℤ) : ℤ := l + d₁ + (d₁ + 4) * j

/-- `E_j`, the error of the cubes of the annulus around `z + □_i`, at their own scale `i - 2`. -/
@[expose] noncomputable def ladderError [NeZero d] (M : ABKModel d) (z : Vec d) (i : ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  qiresampleE M (i - 2) (fun k : Fin (exjN d + 1) ↦ exreplCentre z i (exjIdx k)) ω

/-- `H̃_j = ∑_{i-d₁<k≤0} 3^{-(1-γ)(k-i+d₁)} ζ_k(z + □_{i+2})`. -/
@[expose] noncomputable def ladderShell (γ : ℝ) (d₁ : ℕ) (z : Vec d) (i : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  exprojShellPsi γ (cube z (i + 2)) (i - d₁) 0 ω

/-- `𝒢_j`, the shells of scale larger than `i - d₁` and the others outside `z + □_i`. -/
@[expose] noncomputable def ladderSigma (M : ABKModel d) (d₁ : ℕ) (z : Vec d) (i : ℤ) :
    MeasurableSpace (ℤ → ShellField d) :=
  sigmaGT M (i - d₁) ⊔ sigmaLE M (i - d₁) (cube z i)ᶜ

/-- `B_j = {E_j ≤ K_e} ∩ {H̃_j ≤ K_h}`. -/
@[expose] def goodRung [NeZero d] (M : ABKModel d) (γ : ℝ) (d₁ : ℕ) (z : Vec d) (Ke Kh : ℝ) (i : ℤ) :
    Set (ℤ → ShellField d) :=
  {ω | ladderError M z i ω ≤ Ke ∧ ladderShell γ d₁ z i ω ≤ Kh}

/-- `E_j` reads the shells of scale at most `i - 2` on the annulus. -/
theorem measurable_ladderError [NeZero d] (M : ABKModel d) (z : Vec d) {i m : ℤ} (hm : i - 2 ≤ m) :
    Measurable[sigmaLE M m (exreplAnnulus z i)] (ladderError M z i) := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M m (exreplAnnulus z i)
  exact (Finset.measurable_fun_sum _ fun k _ ↦ (measurable_error_sigmaLE M (by norm_num) hm
    (qiwinB6_closure_annulus z i (exjIdx_mem k))).pow_const 2).sqrt

theorem exreplAnnulus_subset_compl (z : Vec d) (i : ℤ) : exreplAnnulus z i ⊆ (cube z i)ᶜ := fun x hx hx' ↦ by
  have h := mem_cube_iff_norm_sub_lt.1 hx'
  have h1 := hx.1
  have : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
  linarith

/-- **Part (c)**: `B_j` is measurable for `𝒢_j`. -/
theorem measurableSet_goodRung [NeZero d] (M : ABKModel d) (γ : ℝ) {d₁ : ℕ} (z : Vec d) (Ke Kh : ℝ) (i : ℤ) :
    MeasurableSet[ladderSigma M d₁ z i] (goodRung M γ d₁ z Ke Kh i) := by
  have h1 : sigmaLE M (max (i - 2) (i - d₁)) (exreplAnnulus z i) ≤ ladderSigma M d₁ z i :=
    le_sup_right.trans (IntermittentField.exmax_sigma_le M (le_max_right _ _) (exreplAnnulus_subset_compl z i))
  have h2 := (measurable_ladderError M z (le_max_left (i - 2) (i - d₁))).mono h1 le_rfl
  have h3 := (measurable_exprojShellPsi M γ (cube_isDomain z (i + 2)).2.1 (i - d₁) 0).mono
    (le_sup_left : _ ≤ ladderSigma M d₁ z i) le_rfl
  let : MeasurableSpace (ℤ → ShellField d) := ladderSigma M d₁ z i
  exact (measurableSet_le h2 measurable_const).inter (measurableSet_le h3 measurable_const)

/-- `ψ` over a longer range of scales is comparable to `ψ` over the shorter one. -/
private theorem exprojShellPsi_le_mul {γ : ℝ} (hγ0 : 0 ≤ γ) (U : Set (Vec d)) (a : ℤ) (n : ℕ)
    (ω : ℤ → ShellField d) :
    exprojShellPsi γ U (a + n) 0 ω ≤ (3 : ℝ) ^ n * exprojShellPsi γ U a 0 ω := by
  unfold exprojShellPsi
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ioc_subset_Ioc_left (by lia)) fun k _ _ ↦ ?_)
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (exproj_shellSize_nonneg _ _ _ _)
    rw [← Real.rpow_natCast, ← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    nlinarith [mul_nonneg hγ0 (Nat.cast_nonneg (α := ℝ) n)]
  · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (exproj_shellSize_nonneg _ _ _ _))

/-- **Part (c)**: `Z_j ≤ C_z (1 + K_e + K_h)³` on `B_j`. -/
theorem exists_goodRung_error_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ d₁ : ℕ, 2 ≤ d₁ → ∃ C : ℝ, 1 ≤ C ∧ ∀ γ (M : ABKModel d), IsShellModel M γ cstar →
      γ ≤ γ₀ → ∀ (z : Vec d) (i : ℤ), i ≤ 2 → ∀ Ke Kh : ℝ, ∀ ω ∈ goodRung M γ d₁ z Ke Kh i,
      qiresampleZ M (i - 2) 0 (fun k : Fin (exjN d + 1) ↦ exreplCentre z i (exjIdx k)) ω ≤
        C * (1 + Ke + Kh) ^ 3 := by
  obtain ⟨γ₀, C, hγ₀, hC, H⟩ := qiresample_Z_le (d := d) hd hcstar (81 * Real.sqrt d)
  refine ⟨min γ₀ 1, by positivity, fun d₁ hd₁ ↦ ⟨1 + C * ((3 : ℝ) ^ d₁) ^ 3, by simp; positivity,
    fun γ M hM hγ z i hi Ke Kh ω hω ↦ ?_⟩⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ1 := hγ.trans (min_le_right _ _)
  have h := H γ M hM (hγ.trans (min_le_left _ _)) (i := i - 2) (m := 0) (by lia)
    (U := cube z (i + 2)) (cube_isDomain z _).1 (compare_rotCube_one z _ ▸
      (isOpenBoundedConvexDomain_rotCube (one_mem _) z _).2.2) (fun y hy x hx ↦ ?_)
    (fun k : Fin (exjN d + 1) ↦ exreplCentre z i (exjIdx k)) (fun k ↦ ?_) ω
  · obtain ⟨h1, h2⟩ := hω
    have hE : 0 ≤ ladderError M z i ω := Real.sqrt_nonneg _
    have hH : 0 ≤ ladderShell γ d₁ z i ω := exproj_shellPsi_nonneg _ _ _ _ _
    have h3 : exprojShellPsi γ (cube z (i + 2)) (i - 2) 0 ω ≤ (3 : ℝ) ^ d₁ * ladderShell γ d₁ z i ω := by
      have h4 := exprojShellPsi_le_mul hγ0.le (cube z (i + 2)) (i - d₁) (d₁ - 2) ω
      rw [show i - (d₁ : ℤ) + (d₁ - 2 : ℕ) = i - 2 by lia] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ hH)
      exact pow_le_pow_right₀ (by norm_num) (by lia)
    have hs : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hγ1
    have h30 : (1 : ℝ) ≤ (3 : ℝ) ^ d₁ := one_le_pow₀ (by norm_num)
    have h5 : 1 + qiresampleE M (i - 2) (fun k : Fin (exjN d + 1) ↦ exreplCentre z i (exjIdx k)) ω +
        Real.sqrt γ * exprojShellPsi γ (cube z (i + 2)) (i - 2) 0 ω ≤ (3 : ℝ) ^ d₁ * (1 + Ke + Kh) := by
      have h6 : Real.sqrt γ * exprojShellPsi γ (cube z (i + 2)) (i - 2) 0 ω ≤ 1 * ((3 : ℝ) ^ d₁ * Kh) :=
        mul_le_mul hs (h3.trans (by gcongr)) (exproj_shellPsi_nonneg _ _ _ _ _) zero_le_one
      change 1 + ladderError M z i ω + _ ≤ _
      nlinarith
    have h50 : 0 ≤ 1 + qiresampleE M (i - 2) (fun k : Fin (exjN d + 1) ↦ exreplCentre z i (exjIdx k)) ω +
        Real.sqrt γ * exprojShellPsi γ (cube z (i + 2)) (i - 2) 0 ω :=
      add_nonneg (add_nonneg zero_le_one hE) (mul_nonneg (Real.sqrt_nonneg _) (exproj_shellPsi_nonneg _ _ _ _ _))
    have h7 : 1 ≤ (1 + Ke + Kh) ^ 3 := one_le_pow₀ (by linarith)
    calc _ ≤ _ := h
      _ ≤ 1 + C * ((3 : ℝ) ^ d₁ * (1 + Ke + Kh)) ^ 3 := by gcongr
      _ ≤ _ := by rw [mul_pow]; linarith
  · refine (vecNorm_sub_le_of_mem_cube z (i + 2) hy hx).trans_eq ?_
    rw [show i + 2 = i - 2 + 4 by ring, zpow_add₀ three_ne_zero]
    norm_num; ring
  · rw [compare_rotCube_one]
    exact subset_closure.trans ((qiwinB6_closure_annulus z i (exjIdx_mem k)).trans (exreplAnnulus_subset z i))

/-- `∑_{1≤n≤N} (1 + n) 2^{-n} ≤ 3`, over a range of scales. -/
private theorem sum_weight_le (a : ℤ) (N : ℕ) :
    ∑ k ∈ Finset.Ioc a (a + N), (1 / 2 : ℝ) ^ (k - a).toNat * (1 + (k - a : ℤ)) ≤ 3 - (N + 3) / 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : Finset.Ioc a (a + (N + 1 : ℕ)) = insert (a + (N + 1 : ℕ)) (Finset.Ioc a (a + N)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Ioc]; push_cast; lia
    rw [h, Finset.sum_insert (by simp), add_sub_cancel_left, Int.toNat_natCast]
    refine (add_le_add_right ih _).trans_eq ?_
    push_cast
    rw [pow_succ, pow_succ, one_div, inv_pow]
    field_simp
    ring

/-- If the shells between `a` and `b` have the sizes at most `K (1 + (k - a)) / 4`, then their part of the
sum is at most `¾ K`. -/
private theorem exprojShellPsi_mid_le {γ K : ℝ} (hγ : γ ≤ 1 / 4) (hK : 0 ≤ K) (U : Set (Vec d)) {a b : ℤ}
    (hab : a ≤ b) (ω : ℤ → ShellField d)
    (h : ∀ k ∈ Finset.Ioc a b, exprojShellSize γ U k ω ≤ 2 * (K / 8 * (1 + (k - a : ℤ)))) :
    exprojShellPsi γ U a b ω ≤ 3 / 4 * K := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by lia⟩
  have h2 : (3 : ℝ) ^ (-(3 / 4) : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg three_pos.le, one_div]
    refine inv_anti₀ two_pos ((pow_le_pow_iff_left₀ two_pos.le (by positivity) four_ne_zero).1 ?_)
    rw [← Real.rpow_mul_natCast three_pos.le]
    norm_num
  calc _ ≤ ∑ k ∈ Finset.Ioc a (a + N), K / 4 * ((1 / 2 : ℝ) ^ (k - a).toNat * (1 + (k - a : ℤ))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 := (Finset.mem_Ioc.1 hk).1
        obtain ⟨n, hn⟩ : ∃ n : ℕ, k - a = n := ⟨(k - a).toNat, by lia⟩
        have h3 : (3 : ℝ) ^ (-(1 - γ) * ((k - a : ℤ) : ℝ)) ≤ (1 / 2 : ℝ) ^ (k - a).toNat := by
          rw [hn, Int.toNat_natCast, Int.cast_natCast, Real.rpow_mul three_pos.le, Real.rpow_natCast]
          refine pow_le_pow_left₀ (by positivity) (le_trans ?_ h2) n
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        refine (mul_le_mul h3 (h k hk) (exproj_shellSize_nonneg _ _ _ _) (by positivity)).trans_eq (by ring)
    _ ≤ K / 4 * 3 := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((sum_weight_le a N).trans ?_) (by positivity)
        linarith [show (0 : ℝ) ≤ (N + 3) / 2 ^ N by positivity]
    _ = _ := by ring

/-- **The deterministic part of (d).** If `H̃ > K` on the smaller set `U` from the scale `a`, and `H̃ ≤ K` on
the larger set `V` from the scale `b ≥ a + 4`, then a shell between the two scales is large on `U`. -/
theorem exists_large_shell {γ K : ℝ} (hγ : γ ≤ 1 / 4) (hK : 0 ≤ K) {U V : Set (Vec d)} (hUV : U ⊆ V)
    (hV : Bornology.IsBounded V) {a b : ℤ} (hab : a + 4 ≤ b) (hb : b ≤ 0) {ω : ℤ → ShellField d}
    (hU : K < exprojShellPsi γ U a 0 ω) (hK' : exprojShellPsi γ V b 0 ω ≤ K) :
    ∃ k ∈ Finset.Ioc a b, ENNReal.ofReal (K / 8 * (1 + (k - a : ℤ))) < countShellSup γ k U (ω k) := by
  by_contra! hcon
  have h1 := exprojShellPsi_mid_le hγ hK U (by lia : a ≤ b) ω fun k hk ↦
    exprojShellSize_le_of_countShellSup_le (by
      have : (0 : ℝ) ≤ (k - a : ℤ) := by exact_mod_cast (by have := (Finset.mem_Ioc.1 hk).1; lia : 0 ≤ k - a)
      positivity) (hcon k hk)
  have h2 : exprojShellPsi γ U a 0 ω = exprojShellPsi γ U a b ω +
      ∑ k ∈ Finset.Ioc b 0, (3 : ℝ) ^ (-(1 - γ) * ((k - a : ℤ) : ℝ)) * exprojShellSize γ U k ω := by
    unfold exprojShellPsi
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun k hk hk' ↦ by
      simp only [Finset.mem_Ioc] at hk hk'; lia), Finset.Ioc_union_Ioc_eq_Ioc (by lia) hb]
  have h3 : ∑ k ∈ Finset.Ioc b 0, (3 : ℝ) ^ (-(1 - γ) * ((k - a : ℤ) : ℝ)) * exprojShellSize γ U k ω ≤
      1 / 4 * exprojShellPsi γ V b 0 ω := by
    unfold exprojShellPsi
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← mul_assoc]
    refine mul_le_mul ?_ (exprojShellSize_mono γ hUV hV k ω) (exproj_shellSize_nonneg _ _ _ _) (by positivity)
    have h4 : (3 : ℝ) ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have h5 : (3 : ℝ) ^ (-(1 - γ) * ((k - a : ℤ) : ℝ)) ≤
        (3 : ℝ) ^ (-3 : ℝ) * (3 : ℝ) ^ (-(1 - γ) * ((k - b : ℤ) : ℝ)) := by
      rw [← Real.rpow_add three_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h6 : (4 : ℝ) ≤ b - a := by exact_mod_cast (by lia : (4 : ℤ) ≤ b - a)
      push_cast
      nlinarith
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  linarith

end ScalarMultifractal.One.Diff.Core
