module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import SpontaneousStochasticity.Frozen.Defs.EffectiveDiffusivity
public import IntermittentField.Frozen.Defs.profile
import SpontaneousStochasticity.ABKHomogenization.Homogenization
import SpontaneousStochasticity.Frozen.InviscidEffectiveDiffusivity

/-! The AZ running diffusivity satisfies SS's scaling and size estimates
(§7.1, equations immediately preceding Lemma 7.1). -/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Filter SpontaneousStochasticity
open scoped Topology

namespace IntermittentField

variable {d : ℕ} {γ cstar : ℝ}

/-- The AZ shell-model hypothesis gives the SS shell law on the same sequence space. -/
theorem ivbridge_shellLaw (M : ABKModel d) (hM : IsShellModel M γ cstar) (_hc : 0 < cstar) :
    ShellLaw d γ cstar M.P := by
  obtain ⟨rfl, hcov, -⟩ := hM
  exact ⟨M.shellPrefix, M.J1, M.J2, M.J3, M.J4, hcov⟩

/-- At each positive viscosity AZ and SS use the same running diffusivity. -/
theorem ivbridge_sigmaBar_eq (M : ABKModel d) (hP : ShellLaw d γ cstar M.P) (m : ℤ)
    (ν : {v : ℝ // 0 < v}) :
    sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m = (effectiveDiffusivity M.P hP m ν : ℝ) :=
  rfl

/-- Scaling and comparison with the profile and with lower scales at positive viscosity.
The same threshold gives the inviscid limits and the comparisons at scale zero in §7.1. -/
theorem ivbridge_sigmaBar_bounds (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
      let σ := fun (m : ℤ) (ν : {v : ℝ // 0 < v}) ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m
      ∃ s₀ : ℤ → ℝ,
        (∀ m : ℤ, 0 < s₀ m ∧
          Tendsto (σ m) (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (s₀ m)) ∧
          s₀ m = (3 : ℝ) ^ (γ * (m : ℝ)) * s₀ 0) ∧
        ∀ (m : ℤ) (ν : {v : ℝ // 0 < v}),
          let S := profile ν.1 γ cstar m
          let ν' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-γ * (m : ℝ)) * ν.1,
            mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ν.2⟩
          σ m ν = (3 : ℝ) ^ (γ * (m : ℝ)) * σ 0 ν' ∧
          (1 / 2 * S ≤ σ m ν ∧ σ m ν ≤ 2 * S) ∧
          (∀ n : ℤ, n ≤ m →
            1 / 2 * σ n ν ≤ σ m ν ∧
              σ m ν ≤ 2 * (3 : ℝ) ^ (γ * ((m - n : ℤ) : ℝ)) * σ n ν) ∧
          1 / 2 * Real.sqrt (cstar / γ) ≤ σ 0 ν ∧
          (ν.1 ≤ s₀ 0 → 1 / 4 * s₀ 0 ≤ σ 0 ν ∧ σ 0 ν ≤ 9 * s₀ 0) := by
  obtain ⟨g, hg, -, hsize⟩ := ABKHomogenization.effectiveDiffusivity_scaling_and_size d cstar hc
  obtain ⟨g₀, _, _, -, hinv⟩ := inviscidEffectiveDiffusivity d hd cstar hc
  refine ⟨min g g₀.1, lt_min hg g₀.2.1, ?_⟩
  intro γ hγ hsmall M hM σ
  have hP := ivbridge_shellLaw M hM hc
  obtain ⟨s₀, hs₀, -⟩ := hinv γ ⟨hγ, hsmall.trans (min_le_right _ _)⟩ M.P hP
  let F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] (0 : ℝ))
  have : F.NeBot := by
    refine comap_neBot fun t ht ↦ ?_
    obtain ⟨x, hx⟩ := (nhdsGT_neBot (0 : ℝ)).nonempty_of_mem
      (inter_mem ht self_mem_nhdsWithin)
    exact ⟨⟨x, hx.2⟩, hx.1⟩
  let S₀ := fun v : ℝ ↦ Real.sqrt (v ^ 2 + cstar / γ)
  let A := Real.sqrt (cstar / γ)
  have hA : 0 < A := Real.sqrt_pos.2 (div_pos hc hγ)
  have hS₀ : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ S₀ ν.1) F (𝓝 A) := by
    have hcont : Continuous S₀ := by unfold S₀; fun_prop
    have hzero : S₀ 0 = A := by simp [S₀, A]
    rw [← hzero]
    exact (hcont.continuousAt (x := 0)).tendsto.comp
      ((tendsto_comap : Tendsto Subtype.val F (𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds)
  have size := hsize γ hγ (hsmall.trans (min_le_left _ _)) M.P hP
  have hsize₀ (ν : {v : ℝ // 0 < v}) :
      1 / 2 * S₀ ν.1 ≤ σ 0 ν ∧ σ 0 ν ≤ 2 * S₀ ν.1 := by
    have hp : 0 < S₀ ν.1 := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos hc hγ))
    have h := (size 0 ν).2.1
    simp only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, ← div_eq_mul_inv] at h
    exact ⟨(le_div_iff₀ hp).1 h.1, (div_le_iff₀ hp).1 h.2⟩
  have hlo : 1 / 2 * A ≤ s₀ 0 :=
    le_of_tendsto_of_tendsto (hS₀.const_mul _) (hs₀ 0).2.1
      (Eventually.of_forall fun ν ↦ (hsize₀ ν).1)
  have hhi : s₀ 0 ≤ 2 * A :=
    le_of_tendsto_of_tendsto (hs₀ 0).2.1 (hS₀.const_mul _)
      (Eventually.of_forall fun ν ↦ (hsize₀ ν).2)
  refine ⟨s₀, hs₀, ?_⟩
  intro m ν S ν'
  obtain ⟨hscale, hprofile, hcompare, -, -⟩ := size m ν
  have hp : 0 < S := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (mul_pos (mul_pos hc (inv_pos.mpr hγ)) (Real.rpow_pos_of_pos (by norm_num) _)))
  have hνlo : 1 / 2 * A ≤ σ 0 ν := by
    have h : A ≤ S₀ ν.1 := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (hsize₀ ν).1
  refine ⟨hscale, ⟨(le_div_iff₀ hp).1 hprofile.1, (div_le_iff₀ hp).1 hprofile.2⟩,
    ?_, hνlo, ?_⟩
  · intro n hn
    obtain ⟨h₁, h₂⟩ := hcompare n hn
    exact ⟨(le_div_iff₀ (effectiveDiffusivity M.P hP n ν).2).1 h₁,
      (div_le_iff₀ (effectiveDiffusivity M.P hP n ν).2).1 h₂⟩
  · intro hν
    have hrad : S₀ ν.1 ≤ ν.1 + A := by
      rw [show S₀ ν.1 = Real.sqrt (ν.1 ^ 2 + A ^ 2) by
        rw [show A ^ 2 = cstar / γ from Real.sq_sqrt (div_pos hc hγ).le]]
      refine (Real.sqrt_le_iff).2 ⟨add_nonneg ν.2.le hA.le, ?_⟩
      nlinarith only [mul_nonneg ν.2.le hA.le]
    refine ⟨?_, (hsize₀ ν).2.trans ?_⟩
    · linarith only [hhi, hνlo]
    · linarith only [hrad, hν, hlo, (hs₀ 0).1]

end IntermittentField
