module

public import AnomalousScaling.TwoLevel.B3.Equations
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.FirstOrder.Defs.Quantities
import AnomalousScaling.TwoLevel.B4.ParentDefect
import AnomalousScaling.TwoLevel.B4.ChildDefect
import AnomalousScaling.TwoLevel.B4.GradientOscillation
import AnomalousScaling.TwoLevel.B4.Oscillation
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-!
# The cubes of the chains (1) and (2)

AZ proof of Theorem `t.two.level`(b), Step 4 (`sections/09-two-levels.tex:553-560`): on a cube of
the chains (1) and (2) the window estimates (Lemma `l.two.window`(b)-(d)) bound the defect by the
energy term and the shell factor times the common majorant.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.FirstOrder
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

/-- The affine function `ℓ_e`, `|e| ≤ 1`, has bounded averaged oscillations. -/
theorem exists_twoRem_affine_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (m : ℤ) (e : Vec d), vecNorm e = 1 →
      ∀ {V : Set (Vec d)}, MeasurableSet V → V ⊆ cube z m → ∀ l : ℤ,
        averagedOscillation z m l (fun p ↦ vecDot e p) V ≤ C := by
  obtain ⟨C, hC, H⟩ := exists_twoRem_averagedOscillation_le_of_grad d
  refine ⟨C, hC, fun z m e he V hV hVz l ↦ ?_⟩
  have h := H z m (twoRemAffine z m e) (K := 1) zero_le_one (.of_forall fun p k ↦ by
    rw [twoRemAffine_grad]
    exact (compare_abs_le_vecNorm e k).trans_eq he) hV hVz l
  rwa [twoRemAffine_toFun, mul_one] at h

variable {d : ℕ} [NeZero d]

/-- A cube of the chain (1). -/
theorem exists_twoRem_parent_cube {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ω : ℤ → ShellField d) (c L m : ℤ) (x z : Vec d) (j : ℤ),
      cube z j ⊆ cube x m → c ≤ L → L ≤ m → c < j →
      ∀ (e : Vec d), vecNorm e = 1 → ∀ (u : H1Function (cube x m)) (ψ : Vec d → ℝ),
      MemLp ψ 2 (volume.restrict (cube x m)) →
      ∀ (γ ν σ σL b A δ : ℝ), 0 < σ → 0 ≤ b → 0 ≤ A →
      (∀ k ∈ Finset.Ioc c m, σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ b) →
      (∀ k ∈ Finset.Ioc c m, (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ A) →
      |1 - σ / σL| ≤ δ →
      ∀ (Yn Y0 Ψ : ℝ≥0∞), 1 + Yn ≤ Y0 →
      -- the window estimates on the parent
      (∀ l, c - 1 ≤ l → ENNReal.ofReal (averagedOscillation x m l
          (fun p ↦ u.toFun p - vecDot e p) (cube z j)) ≤ Yn ∧
        ENNReal.ofReal (averagedOscillation x m l u.toFun (cube z j)) ≤ 1 + Yn) →
      ENNReal.ofReal (foEnergy σ ν (cube z j) u.grad) ≤ Y0 →
      (∀ i, c < i → i ≤ j → ∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal
        ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
          averagedOscillation x m l u.toFun (cube z j) ^ 2) ≤ Y0 ^ 2) →
      (∀ l, ENNReal.ofReal (averagedOscillation x m l ψ (cube z j)) ≤ Ψ) →
      let S (k : ℤ) := cube z j + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      let X := ∑ k ∈ Finset.Ioc c m, shellSize γ k (S k) (ω k)
      let E (t : ℝ) := ENNReal.ofReal (homogErrorS t 1 z j (coeffField ν c ω) σ)
      ENNReal.ofReal (twoRemDOne s ν σ σL ω c L m x e u ψ z j) ≤
        E (1 / 16) * Y0 + ENNReal.ofReal (C * b) * X *
          (ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) * Y0 +
            ENNReal.ofReal C * (Yn + ENNReal.ofReal δ + Ψ)) := by
  obtain ⟨C₁, hC₁, H⟩ := exists_twoRem_parent_defect_le d hs
  obtain ⟨Ca, hCa, Haff⟩ := exists_twoRem_affine_oscillation d
  refine ⟨C₁ + 2 + Ca, by linarith only [hC₁, hCa], ?_⟩
  intro ω c L m x z j hq hcL hLm hcj e he u ψ hψ γ ν σ σL b A δ hσ hb hA hbk hAk hδ Yn Y0 Ψ h1
    hosc hen hfrac hpsi S X E
  have hQ : MeasurableSet (cube z j) := (isBox_cube z j).measurableSet
  have hsub : ∀ l, MemLp (fun p ↦ u.toFun p - vecDot e p) 2 (volume.restrict (cube x m)) ∧
      ENNReal.ofReal (averagedOscillation x m l (fun p ↦ u.toFun p - vecDot e p - ψ p)
        (cube z j)) ≤
      ENNReal.ofReal (averagedOscillation x m l (fun p ↦ u.toFun p - vecDot e p) (cube z j)) +
        Ψ := by
    intro l
    have haff : MemLp (fun p ↦ vecDot e p) 2 (volume.restrict (cube x m)) := by
      rw [← twoRemAffine_toFun x m e]
      exact (twoRemAffine x m e).memL2
    have hf := u.memL2.sub haff
    refine ⟨hf, ?_⟩
    refine (ENNReal.ofReal_le_ofReal (twoRem_averagedOscillation_sub_le hQ hq hf hψ)).trans
      (ENNReal.ofReal_add_le.trans (add_le_add le_rfl (hpsi l)))
  have hc : ∀ k, c < k → ∀ l, min k j < l → c - 1 ≤ l := fun k hk l hl ↦ by omega
  have key := H ω c L m x z j hq e u ψ hψ γ ν σ σL b A hσ hb hA hcL hLm hbk hAk Y0 Y0 Yn
    (ENNReal.ofReal Ca) (Yn + Ψ) hen
    (fun k hk ↦ hfrac (min k j) (lt_min (Finset.mem_Ioc.1 hk).1 hcj) (min_le_right _ _))
    (fun k hk l hl _ ↦ ((hosc l (hc k (Finset.mem_Ioc.1 hk).1 l hl)).2).trans h1)
    (fun k hk l hl _ ↦ (hosc l (hc k (hcL.trans_lt (Finset.mem_Ioc.1 hk).1) l hl)).1)
    (fun k _ l _ _ ↦ ENNReal.ofReal_le_ofReal (Haff x m e he hQ hq l))
    (fun k hk l hl _ ↦ ((hsub l).2).trans
      (add_le_add (hosc l (hc k (Finset.mem_Ioc.1 hk).1 l hl)).1 le_rfl))
  refine key.trans (add_le_add le_rfl (mul_le_mul' (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [hCa]) hb)) le_rfl)
    (add_le_add le_rfl ?_)))
  have hK : ∀ r : ℝ, r ≤ C₁ + 2 + Ca → ENNReal.ofReal r ≤ ENNReal.ofReal (C₁ + 2 + Ca) :=
    fun r hr ↦ ENNReal.ofReal_le_ofReal hr
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (C₁ + 2 + Ca) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact hK _ (by linarith only [hC₁, hCa])
  have hCaK : ENNReal.ofReal Ca ≤ ENNReal.ofReal (C₁ + 2 + Ca) :=
    hK _ (by linarith only [hC₁])
  have h1K : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C₁ + 2 + Ca) := le_trans one_le_two h2
  calc Yn + ENNReal.ofReal |1 - σ / σL| * ENNReal.ofReal Ca + (Yn + Ψ)
      = 2 * Yn + ENNReal.ofReal Ca * ENNReal.ofReal |1 - σ / σL| + Ψ := by ring
    _ ≤ ENNReal.ofReal (C₁ + 2 + Ca) * Yn +
          ENNReal.ofReal (C₁ + 2 + Ca) * ENNReal.ofReal δ +
          ENNReal.ofReal (C₁ + 2 + Ca) * Ψ :=
        add_le_add (add_le_add (mul_le_mul' h2 le_rfl)
          (mul_le_mul' hCaK (ENNReal.ofReal_le_ofReal hδ))) (le_mul_of_one_le_left' h1K)
    _ = _ := by ring

/-- A cube of the chain (2). The solution is `t` times a solution with a unit slope. -/
theorem exists_twoRem_child_cube {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ω : ℤ → ShellField d) (c L : ℤ) (x z : Vec d) (j : ℤ),
      cube z j ⊆ cube x L → c < j →
      ∀ (e : Vec d) (t : ℝ), 0 ≤ t → ∀ (v : H1Function (cube x L))
      (γ ν σ b A : ℝ), 0 < σ → 0 ≤ b → 0 ≤ A →
      (∀ k ∈ Finset.Ioc c L, σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ b) →
      (∀ k ∈ Finset.Ioc c L, (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ A) →
      ∀ (Yn Y0 : ℝ≥0∞), 1 + Yn ≤ Y0 →
      (∀ l, c - 1 ≤ l → ENNReal.ofReal (averagedOscillation x L l
          (fun p ↦ v.toFun p - vecDot e p) (cube z j)) ≤ Yn ∧
        ENNReal.ofReal (averagedOscillation x L l v.toFun (cube z j)) ≤ 1 + Yn) →
      ENNReal.ofReal (foEnergy σ ν (cube z j) v.grad) ≤ Y0 →
      (∀ i, c < i → i ≤ j → ∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal
        ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
          averagedOscillation x L l v.toFun (cube z j) ^ 2) ≤ Y0 ^ 2) →
      let S (k : ℤ) := cube z j + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      let X := ∑ k ∈ Finset.Ioc c L, shellSize γ k (S k) (ω k)
      let E (r : ℝ) := ENNReal.ofReal (homogErrorS r 1 z j (coeffField ν c ω) σ)
      ENNReal.ofReal (twoRemDTwo s ν σ ω c L x (t • e) (t • v) z j) ≤
        ENNReal.ofReal t * (E (1 / 16) * Y0 + ENNReal.ofReal (C * b) * X *
          (ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) * Y0 + Yn)) := by
  obtain ⟨C₁, hC₁, H⟩ := exists_twoRem_child_defect_le d hs
  refine ⟨C₁, hC₁, ?_⟩
  intro ω c L x z j hq hcj e t ht v γ ν σ b A hσ hb hA hbk hAk Yn Y0 h1 hosc hen hfrac S X E
  have hc : ∀ k, c < k → ∀ l, min k j < l → c - 1 ≤ l := fun k hk l hl ↦ by omega
  have hscale : ∀ l, averagedOscillation x L l (t • v).toFun (cube z j) =
      t * averagedOscillation x L l v.toFun (cube z j) := by
    intro l
    rw [H1Function.smul_toFun, twoRem_averagedOscillation_const_mul, abs_of_nonneg ht]
  have hscale' : ∀ l, averagedOscillation x L l
        (fun p ↦ (t • v).toFun p - vecDot (t • e) p) (cube z j) =
      t * averagedOscillation x L l (fun p ↦ v.toFun p - vecDot e p) (cube z j) := by
    intro l
    have hfun : (fun p ↦ (t • v).toFun p - vecDot (t • e) p) =
        fun p ↦ t * (v.toFun p - vecDot e p) := by
      funext p
      rw [H1Function.smul_toFun, vecDot_smul_left]
      exact (mul_sub _ _ _).symm
    rw [hfun, twoRem_averagedOscillation_const_mul, abs_of_nonneg ht]
  have hE : foEnergy σ ν (cube z j) (t • v).grad = t * foEnergy σ ν (cube z j) v.grad := by
    have hn : (fun p ↦ vecNorm ((t • v).grad p)) = fun p ↦ t * vecNorm (v.grad p) := by
      funext p
      rw [H1Function.smul_grad, twoRem_vecNorm_smul, abs_of_nonneg ht]
    unfold foEnergy
    rw [hn, normalizedL2On_const_mul, abs_of_nonneg ht]
    ring
  have hfr : ∀ k ∈ Finset.Ioc c L, (∑' l : {l : ℤ // l ≤ min k j},
      ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((min k j - l : ℤ) : ℝ)) *
        averagedOscillation x L l (t • v).toFun (cube z j) ^ 2)) ≤
        (ENNReal.ofReal t * Y0) ^ 2 := by
    intro k hk
    rw [H1Function.smul_toFun]
    exact twoRem_weightedOscillation_const_mul x L _ t ht _ _
      (hfrac (min k j) (lt_min (Finset.mem_Ioc.1 hk).1 hcj) (min_le_right _ _))
  have key := H ω c L x z j hq (t • e) (t • v) γ ν σ b A hσ hb hA hbk hAk
    (ENNReal.ofReal t * Y0) (ENNReal.ofReal t * Y0) (ENNReal.ofReal t * Yn)
    (by rw [hE, ENNReal.ofReal_mul ht]; exact mul_le_mul' le_rfl hen) hfr
    (fun k hk l hl _ ↦ by
      rw [hscale, ENNReal.ofReal_mul ht]
      exact mul_le_mul' le_rfl
        (((hosc l (hc k (Finset.mem_Ioc.1 hk).1 l hl)).2).trans h1))
    (fun k hk l hl _ ↦ by
      rw [hscale', ENNReal.ofReal_mul ht]
      exact mul_le_mul' le_rfl (hosc l (hc k (Finset.mem_Ioc.1 hk).1 l hl)).1)
  exact key.trans_eq (by ring)

end AnomalousScaling.TwoLevel
