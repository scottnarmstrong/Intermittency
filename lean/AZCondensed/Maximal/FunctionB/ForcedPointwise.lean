module

public import AZCondensed.Maximal.FunctionB.ForcedEnergy
public import AZCondensed.Frozen.Defs.blockLength
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Model.Basic.Domains
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-! # The interior gradient bound with the outer solution-pair size. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Maximal

variable {d : ℕ}

private theorem forcing_cube_subset {x z : Vec d} {m i : ℤ}
    (hx : x ∈ cube z (m - 2)) (hi : i ≤ m - 1) : cube x i ⊆ cube z m := by
  have hn : ‖x - z‖ ≤ (3 : ℝ) ^ (m - 2) / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
    simpa only [Pi.sub_apply, Real.norm_eq_abs, div_eq_mul_inv, one_mul, mul_one, mul_comm _ (2 : ℝ)⁻¹] using
      (Prelim.mem_cube_iff_coord.1 hx k).le
  apply (Prelim.cube_subset_cube_iff (by omega) x z).2
  have hi' : (3 : ℝ) ^ i ≤ 3 ^ (m - 1) := zpow_le_zpow_right₀ (by norm_num) hi
  have h₁ : (3 : ℝ) ^ (m - 2) * 3 = 3 ^ (m - 1) := by
    rw [← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have h₂ : (3 : ℝ) ^ (m - 1) * 3 = 3 ^ m := by
    rw [← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
  linarith only [hn, hi', h₁, h₂, zpow_pos (by norm_num : (0 : ℝ) < 3) (m - 2)]

private theorem forcing_oscillation_mul (Q : Set (Vec d)) (i : ℤ)
    (u : Vec d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    oscillationScaled i Q (fun y ↦ t * u y) = t * oscillationScaled i Q u := by
  have hav : volumeAverage Q (fun y ↦ t * u y) = t * volumeAverage Q u := by
    rw [volumeAverage, integral_const_mul, volumeAverage]
    ring
  rw [oscillationScaled, oscillationScaled, hav]
  simp_rw [← mul_sub]
  rw [normalizedL2On_const_mul, abs_of_nonneg ht]
  ring

private theorem forcing_sizeDelta_congr {Q : Set (Vec d)} (M : ABKModel d) (i : ℤ)
    {g g' : Vec d → Vec d} (he : g =ᵐ[volume.restrict Q] g') :
    sizeDelta M i Q g = sizeDelta M i Q g' := by
  unfold sizeDelta holderHalfSeminorm
  congr 1
  refine iInf_congr fun f ↦ ?_
  have h : (f =ᵐ[volume.restrict Q] g) = (f =ᵐ[volume.restrict Q] g') :=
    propext ⟨(·.trans he), (·.trans he.symm)⟩
  rw [h]

private theorem forcing_sizeDelta_mul_le (Q : Set (Vec d)) (M : ABKModel d) (i : ℤ)
    (g : VectorL2 Q) {t : ℝ} (ht : 0 < t) :
    sizeDelta M i Q (t • g : VectorL2 Q) ≤ ENNReal.ofReal t * sizeDelta M i Q g := by
  rw [forcing_sizeDelta_congr M i (Lp.coeFn_smul t g), sizeDelta, sizeDelta,
    mul_left_comm (ENNReal.ofReal t)]
  refine mul_le_mul' le_rfl ?_
  unfold holderHalfSeminorm
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun f ↦ ?_
  rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun hf ↦ ?_
  have htf : (t • f : Vec d → Vec d) =ᵐ[volume.restrict Q] t • (g : Vec d → Vec d) :=
    hf.mono fun _ hy ↦ by simp only [Pi.smul_apply, hy]
  refine (iInf_le_of_le (t • f) (iInf_le_of_le htf ?_))
  simp only [Pi.smul_apply, ← smul_sub, Book.Ch02.vecNorm, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, mul_div_assoc, ENNReal.ofReal_mul ht.le]
  simp only [ENNReal.mul_iSup]
  rfl

private theorem forcing_weakSolution_mul {Q : Set (Vec d)} {a : CoeffField d}
    {u : H1Function Q} {g : VectorL2 Q} (hu : IsDivFormWeakSolutionOn a Q u g) (t : ℝ) :
    IsDivFormWeakSolutionOn a Q (t • u) (t • g : VectorL2 Q) := by
  intro φ
  have hg : (fun y ↦ vecDot ((t • g : VectorL2 Q) y) (φ.toH1Function.grad y)) =ᵐ[volume.restrict Q]
      fun y ↦ t * vecDot (g y) (φ.toH1Function.grad y) := by
    filter_upwards [Lp.coeFn_smul t g] with y hy
    rw [hy, Pi.smul_apply, vecDot_smul_left]
  simp_rw [H1Function.smul_grad, matVecMul_smul, vecDot_smul_left, integral_const_mul]
  rw [integral_congr_ae hg, integral_const_mul, hu φ, mul_neg]

/-- Section 7 (forced pointwise). The interior gradient energy is bounded by the local coefficient
error,
the localized regularity witness and the outer normalized size. -/
theorem local_forced_gradient_le_outer_size_of_inputs (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    (J : ℕ) (_hJ : 64 ≤ J) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_local_caccioppoli_forced :
      ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
      ∀ a : CoeffField d,
      (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
      (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      ∀ (w : H1Function (cube y n)) (g : VectorL2 (cube y n)),
        Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
        IsDivFormWeakSolutionOn a (cube y n) w g →
        Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y (n - 2)) w.grad ≤
          C * (1 + homogenizationError y n (1 / 16) a σ) ^ 4 *
            (oscillationScaled n (cube y n) w.toFun +
              (3 : ℝ) ^ ((n : ℝ) / 4) / σ * (Prelim.fracSeminorm (1 / 4) (cube y n) g).toReal))
    (e_diffusivity :
      ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ l l' : ℤ, l ≤ l' →
        (sigmaBar M l)⁻¹ * (3 : ℝ) ^ (γ * (l : ℝ)) ≤
          2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ ∧
        (1 / 2 : ℝ) * sigmaBar M l ≤ sigmaBar M l' ∧
        sigmaBar M l' ≤ 2 * (3 : ℝ) ^ (γ * ((l' - l : ℤ) : ℝ)) * sigmaBar M l)
    (e_budget_descent :
      2 ≤ d → ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z y : Vec d) (k j : ℤ) (g : Vec d → Vec d),
        cube z k ⊆ cube y j →
        sizeDelta M k (cube z k) g ≤
          ENNReal.ofReal ((3 : ℝ) ^ (-((j - k : ℤ) : ℝ) / 2) *
            (sigmaBar M j / sigmaBar M k)) * sizeDelta M j (cube y j) g ∧
        ENNReal.ofReal ((3 : ℝ) ^ (-((j - k : ℤ) : ℝ) / 2) *
            (sigmaBar M j / sigmaBar M k)) * sizeDelta M j (cube y j) g ≤
          ENNReal.ofReal (2 * (3 : ℝ) ^ (-(1 / 2 - γ) * ((j - k : ℤ) : ℝ))) *
            sizeDelta M j (cube y j) g)
    (e_local_regularity_oscillation :
      ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ δ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m : ℤ),
      let W := cube z (m + 1)
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ, Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (K * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion, 1 ≤ D ω ∧
          ∀ (L : ℤ), m ≤ L → ∀ (u : H1Function W) (G : VectorL2 W),
          IsNormalizedPair M (m + 1) W (coeffField M.nu L ω) u G →
          ∀ (x : Vec d), x ∈ cube z m → ∀ (i : ℤ), i ≤ m →
            oscillationScaled i (cube x i) u.toFun ≤
              K * (3 : ℝ) ^ (K * Real.sqrt γ * ((m : ℝ) - i)) * D ω) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ : Vec d) (m₀ : ℤ),
    let W := cube z₀ m₀
    ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ, Measurable D ∧
      (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
      ∀ᵐ ω ∂M.P.toMeasure.completion, 1 ≤ D ω ∧
      ∀ (x : Vec d) (j : ℤ), x ∈ cube z₀ (m₀ - 2) →
      3 ≤ m₀ - j → ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      ∀ (u : H1Function W) (G : VectorL2 W),
      IsDivFormWeakSolutionOn (coeffField M.nu m₀ ω) W u G →
      ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j) *
        vectorNormalizedL2On (cube x j) u.grad) ≤
        ENNReal.ofReal (C * (1 + homogenizationError x (j + 2) (1 / 16)
          (fun y ↦ coeffField M.nu m₀ ω y - coarseShellAverage x (j + 2) m₀ ω)
          (sigmaBar M (j + 2))) ^ 4 * D ω) * normalizedSize M m₀ W u G := by
  obtain ⟨A, γ₁, hA, hγ₁, _, Hgrad⟩ := local_forced_gradient_le_size_of_inputs d
    e_local_caccioppoli_forced e_diffusivity cstar hcstar.1 hcstar.2
  obtain ⟨_, _, Hdes⟩ := e_budget_descent hd
  obtain ⟨_, γ₂, _, hγ₂, hγ₂₄, Hdes⟩ := Hdes cstar hcstar.1 hcstar.2
  obtain ⟨K, γ₃, hK, hγ₃, Hosc⟩ := e_local_regularity_oscillation
  let C₀ : ℝ := max 256 (3 * (J : ℝ))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C := 1 + K + A * (K * (3 : ℝ) ^ K + 2)
  have hAC : A * (K * (3 : ℝ) ^ K + 2) ≤ C := le_add_of_nonneg_left (by positivity)
  have hKC : K ≤ C := by dsimp [C]; linarith [show 0 ≤ A * (K * (3 : ℝ) ^ K + 2) by positivity]
  have hC : 1 ≤ C := by dsimp [C]; linarith [show 0 ≤ A * (K * (3 : ℝ) ^ K + 2) by positivity]
  refine ⟨C₀, le_rfl, C, min C₀⁻¹ (min γ₁ (min γ₂ γ₃)), hC,
    lt_min (inv_pos.mpr hC₀) (lt_min hγ₁ (lt_min hγ₂ hγ₃)), min_le_left _ _, ?_⟩
  intro γ hγ hsm p _ _ M hM hR z₀ m₀ W
  have hg₁ := hsm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg₂ := hsm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hg₃ := hsm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγ₄ := hg₂.trans hγ₂₄
  obtain ⟨D, hDm, hDm' , hDa⟩ := Hosc γ hγ hg₃ M hM hR z₀ (m₀ - 1)
  rw [sub_add_cancel] at hDa
  refine ⟨D, hDm, ?_, ?_⟩
  · refine (lintegral_mono_ae ?_).trans hDm'
    filter_upwards [hDa] with ω hω
    exact ENNReal.rpow_le_rpow_of_exponent_le
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hω.1)
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hKC (Real.sqrt_nonneg _)))
  · filter_upwards [hDa] with ω hω
    refine ⟨hω.1, ?_⟩
    intro x j hx hj hgap u G hsol
    let i := j + 2
    let Q := cube x i
    have hi : i ≤ m₀ - 1 := by dsimp [i]; omega
    have hsub := forcing_cube_subset hx hi
    let v := u.restrict (Model.cube_isDomain x i).1 hsub
    have hmem : MemVectorL2 Q G := (Lp.memLp G).mono_measure (Measure.restrict_mono hsub le_rfl)
    let g := hmem.toLp G
    have hg : g =ᵐ[volume.restrict Q] G := hmem.coeFn_toLp
    have hsolv : IsDivFormWeakSolutionOn (coeffField M.nu m₀ ω) Q v g := by
      intro φ
      refine (isDivFormWeakSolutionOn_restrict (Model.cube_isDomain x i).1 hsub hsol φ).trans ?_
      congr 1
      exact integral_congr_ae (hg.mono fun y hy ↦ by dsimp only; rw [hy])
    let N := normalizedSize M m₀ W u G
    let E := homogenizationError x i (1 / 16)
      (fun y ↦ coeffField M.nu m₀ ω y - coarseShellAverage x i m₀ ω) (sigmaBar M i)
    have hE : 0 ≤ E := Real.sqrt_nonneg _
    have hD₀ : 0 < D ω := zero_lt_one.trans_le hω.1
    by_cases hN : N = ⊤
    · change _ ≤ ENNReal.ofReal (C * (1 + E) ^ 4 * D ω) * N
      rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
    have hN₀ : 0 ≤ N.toReal := ENNReal.toReal_nonneg
    have hδle : sizeDelta M i Q g ≤ 2 * N := by
      rw [forcing_sizeDelta_congr M i hg]
      obtain ⟨h₁, h₂⟩ := Hdes γ hγ hg₂ M hM hR x z₀ i m₀ G hsub
      refine h₁.trans (h₂.trans ?_)
      have ht : (3 : ℝ) ^ (-(1 / 2 - γ) * ((m₀ - i : ℤ) : ℝ)) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (by exact_mod_cast (show 0 ≤ m₀ - i by omega))
      refine mul_le_mul' ?_ (le_add_left le_rfl)
      have := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 2) ht)
      simpa only [mul_one, ENNReal.ofReal_ofNat] using this
    have hosc : oscillationScaled i Q u.toFun ≤ (K * (3 : ℝ) ^ K * D ω) * N.toReal := by
      let F := K * (3 : ℝ) ^ K * D ω
      have hF : 0 < F := by dsimp [F]; positivity
      apply le_of_forall_sub_le
      intro ε hε
      let t := (N.toReal + ε / F)⁻¹
      have hpos : 0 < N.toReal + ε / F := by positivity
      have ht : 0 < t := inv_pos.mpr hpos
      have hn : IsNormalizedPair M m₀ W (coeffField M.nu m₀ ω) (t • u) (t • G) := by
        refine ⟨forcing_weakSolution_mul hsol t, ?_⟩
        unfold normalizedSize
        rw [H1Function.smul_toFun, forcing_oscillation_mul _ _ _ ht.le, ENNReal.ofReal_mul ht.le]
        refine (add_le_add_right (forcing_sizeDelta_mul_le W M m₀ G ht) _).trans ?_
        rw [← mul_add]
        change ENNReal.ofReal t * N ≤ 1
        rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [t]
        rw [← div_eq_inv_mul, div_le_one hpos]
        exact le_add_of_nonneg_right (by positivity)
      have hxm : x ∈ cube z₀ (m₀ - 1) := by
        apply (Prelim.cube_subset_cube_iff (by omega) z₀ z₀).2 _ hx
        rw [sub_self, norm_zero, mul_zero, sub_nonneg]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hn' : IsNormalizedPair M (m₀ - 1 + 1) W (coeffField M.nu m₀ ω) (t • u) (t • G) := by
        simpa only [sub_add_cancel] using hn
      have ho := hω.2 m₀ (by omega) (t • u) (t • G) hn' x hxm i hi
      have hgap' : Real.sqrt γ * ((m₀ - 1 : ℤ) - (i : ℝ)) ≤ 1 := by
        have hsq := Real.sqrt_pos.2 hγ
        rw [show (-(1 / 2 : ℝ)) = -(1 / 2 : ℝ) by rfl, Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow] at hgap
        have hh := (le_div_iff₀ hsq).1 (by simpa only [one_div] using hgap :
          ((m₀ - j : ℤ) : ℝ) ≤ 1 / Real.sqrt γ)
        have hab : ((m₀ - 1 : ℤ) - (i : ℝ)) ≤ ((m₀ - j : ℤ) : ℝ) := by
          dsimp [i]
          push_cast
          linarith
        exact (mul_le_mul_of_nonneg_left hab hsq.le).trans (by simpa only [mul_comm] using hh)
      have hpw : (3 : ℝ) ^ (K * Real.sqrt γ * (((m₀ - 1 : ℤ) : ℝ) - i)) ≤ 3 ^ K := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        calc
          _ = K * (Real.sqrt γ * (((m₀ - 1 : ℤ) : ℝ) - i)) := by ring
          _ ≤ K := mul_le_of_le_one_right hK.le hgap'
      rw [H1Function.smul_toFun, forcing_oscillation_mul _ _ _ ht.le] at ho
      have hmul := ho.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpw hK.le) hD₀.le)
      change (N.toReal + ε / F)⁻¹ * _ ≤ F at hmul
      rw [← div_eq_inv_mul, div_le_iff₀ hpos, mul_add, mul_div_cancel₀ _ hF.ne'] at hmul
      linarith only [hmul]
    have hnQ : normalizedSize M i Q v g ≤
        ENNReal.ofReal ((K * 3 ^ K + 2) * D ω) * N := by
      have h₁ := ENNReal.ofReal_le_ofReal hosc
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hN] at h₁
      change ENNReal.ofReal (oscillationScaled i Q u.toFun) + sizeDelta M i Q g ≤ _
      refine (add_le_add h₁ hδle).trans ?_
      rw [← add_mul]
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [hω.1])
    refine (Hgrad γ hγ hg₁ M hM hR x j m₀ ω v g hsolv).trans ?_
    refine (mul_le_mul' le_rfl hnQ).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' ?_ le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = A * (K * (3 : ℝ) ^ K + 2) * (1 + E) ^ 4 * D ω := by ring
      _ ≤ C * (1 + E) ^ 4 * D ω := by gcongr

end AZCondensed.Maximal
