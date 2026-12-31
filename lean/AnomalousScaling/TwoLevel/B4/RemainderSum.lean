module

public import AnomalousScaling.TwoLevel.B3.Equations
public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.TwoLevel.A1.ChainMajorant
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.TwoLevel.B3.Remainder
import AnomalousScaling.TwoLevel.B4.ShellNormalization
import Mathlib.Order.Interval.Finset.SuccPred

/-!
# Summing the three pointwise chain bounds

Keep the three chains disjoint to count their cubes with multiplicity.
Normalize each shell factor after summing the defects over its chain.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open AnomalousScaling.Root AnomalousScaling.Block
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

private theorem twoRem_sum_top {A : Type*} [AddCommMonoid A] {l m : ℤ} (h : l < m)
    (F : ℤ → A) :
    ∑ j ∈ Finset.Ioc l m, F j = F m + ∑ j ∈ Finset.Ioc l (m - 1), F j := by
  have he := Finset.insert_Ioc_pred_right_eq_Ioc h
  change insert m (Finset.Ioc l (m - 1)) = Finset.Ioc l m at he
  rw [← he, Finset.sum_insert (by simp)]

private theorem twoRem_sum_centres {d : ℕ} (b x : Vec d) {l m : ℤ} (h : l < m)
    (D : Vec d → ℤ → ℝ) :
    ∑ j ∈ Finset.Ioc l m, D (parentChainCentre b x m j) j =
      D b m + ∑ j ∈ Finset.Ioc l (m - 1), D x j := by
  rw [twoRem_sum_top h]
  simp only [parentChainCentre, ite_true]
  exact congrArg (D b m + ·) (Finset.sum_congr rfl fun j hj ↦
    congrArg (D · j) (ite_eq_right (by have := (Finset.mem_Ioc.1 hj).2; omega)))

/-- Assemble the pointwise remainder bound from the energy and shell
majorants on the individual cubes. The top cube of each of the first
two chains is centered on its own domain. -/
theorem exists_twoRem_remainder_sum_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (n c L' L m : ℤ)
      (hsc : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m), c ≤ L → L' + 6 ≤ L → L < m →
      ∀ (pair : pairIndex d n L' L m) (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ ξ : Vec d,
      let b := latticePt n (0 : Fin d → ℤ)
      let y := latticePt n pair.1.1
      let x := latticePt n pair.1.2
      let t := matVecMul (blockFresh M hsc pair ω) ξ
      ∀ (u : H1Function (cube b m)) (v : H1Function (cube y L)) (ψ : H1Function (cube b m)),
        u.toFun =ᵐ[volume.restrict (cube b m)] twoU M n m ω ξ →
        v.toFun =ᵐ[volume.restrict (cube y L)] twoV M hsc pair ω ξ →
        ψ.toFun =ᵐ[volume.restrict (cube b m)] ZeroTraceSobolev.toL2 (twoPsi M n L m ω ξ) →
        let J₁ := Finset.Ioc (L - 5) m
        let J₂ := Finset.Ioc (L - 5) L
        let J₃ := Finset.Ioc L' (L - 5)
        let I := ((↑J₁ : Type) ⊕ (↑J₂ : Type)) ⊕ (↑J₃ : Type)
        let scale : I → ℤ := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
        let centre : I → Vec d := Sum.elim (Sum.elim
          (fun j : (↑J₁ : Type) ↦ parentChainCentre b x m j)
          (fun j : (↑J₂ : Type) ↦ parentChainCentre y x L j)) (fun _ ↦ x)
        let D₁ := twoRemDOne s M.nu (sigmaBar M c) (sigmaBar M L) ω c L m b ξ u ψ.toFun
        let D₂ := twoRemDTwo s M.nu (sigmaBar M c) ω c L y (ξ + t) v
        let D₃ := twoRemDThree s M.nu (sigmaBar M c) (sigmaBar M L) ω c L m y ξ t u v ψ.toFun x
        let defect : I → ℝ := Sum.elim (Sum.elim
          (fun j : (↑J₁ : Type) ↦ D₁ (parentChainCentre b x m j) j)
          (fun j : (↑J₂ : Type) ↦ D₂ (parentChainCentre y x L j) j)) (fun j ↦ D₃ j)
        let S (a : I) (k : ℤ) := cube (centre a) (scale a) + Set.univ.pi fun _ : Fin d ↦
          Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
        let g (a : I) (k : ℤ) := (1 : ℝ) + ((scale a - k).toNat : ℝ)
        let G (a : I) (k : ℤ) :=
          ENNReal.ofReal (Real.sqrt M.gamma * (g a k) ^ (-(1 / 2 : ℝ))) *
            shellSize M.gamma k (S a k) (ω k)
        ∀ E P : I → ℝ≥0∞,
          (∀ a, ENNReal.ofReal (defect a) ≤ ENNReal.ofReal (vecNorm ξ) *
            (E a + ENNReal.ofReal (Real.sqrt M.gamma) *
              (∑ k ∈ Finset.Ioc c m, shellSize M.gamma k (S a k) (ω k)) * P a)) →
          ENNReal.ofReal (vecNorm (matVecMul (coarseSlope M hsc pair ω - twoLinearSlope M hsc c pair ω) ξ)) ≤
            ENNReal.ofReal C * ENNReal.ofReal (vecNorm ξ) *
              ((∑ a, ∑ k ∈ Finset.Ioc c m, G a k * (ENNReal.ofReal ((g a k) ^ (1 / 2 : ℝ)) * P a)) +
                ∑ a, E a) := by
  obtain ⟨C, hC, HC⟩ := exists_twoRem_bound d hd hs hs8
  refine ⟨C, hC, ?_⟩
  intro M n c L' L m hsc hc hL hLm pair ω hω ξ b y x t u v ψ hu hv hψ J₁ J₂ J₃ I scale centre
    D₁ D₂ D₃ defect S g G E P hEP
  have hdnon (a : I) : 0 ≤ defect a := by
    rcases a with (j | j) | j
    all_goals exact blkDefectR_nonneg hs (Annealed.sigmaBar M c).2.le _ _ _ _ _ _ _
  have hsum : ∑ a : I, defect a =
      (D₁ b m + ∑ j ∈ Finset.Ioc (L - 5) (m - 1), D₁ x j) +
      (D₂ y L + ∑ j ∈ Finset.Ioc (L - 5) (L - 1), D₂ x j) +
      ∑ j ∈ Finset.Ioc L' (L - 5), D₃ j := by
    dsimp only [I]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [defect, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort J₁ (fun j ↦ D₁ (parentChainCentre b x m j) j),
      Finset.sum_coe_sort J₂ (fun j ↦ D₂ (parentChainCentre y x L j) j),
      Finset.sum_coe_sort J₃ D₃]
    change (∑ j ∈ Finset.Ioc (L - 5) m, D₁ (parentChainCentre b x m j) j) +
      (∑ j ∈ Finset.Ioc (L - 5) L, D₂ (parentChainCentre y x L j) j) +
      (∑ j ∈ Finset.Ioc L' (L - 5), D₃ j) = _
    rw [twoRem_sum_centres b x (show L - 5 < m by omega) D₁,
      twoRem_sum_centres y x (show L - 5 < L by omega) D₂]
  have h := HC M n c L' L m hsc hc hL hLm pair ω hω ξ u v ψ hu hv hψ
  change _ ≤ C * _ at h
  rw [← hsum] at h
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hdnon a]
  have hsum' := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦ hEP a
  refine (mul_le_mul' le_rfl hsum').trans_eq ?_
  rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_add_distrib, add_comm]
  have hnorm (a : I) : ENNReal.ofReal (Real.sqrt M.gamma) *
      (∑ k ∈ Finset.Ioc c m, shellSize M.gamma k (S a k) (ω k)) * P a =
      ∑ k ∈ Finset.Ioc c m, G a k * (ENNReal.ofReal ((g a k) ^ (1 / 2 : ℝ)) * P a) := by
    simpa only [one_mul] using
      (twoRem_shell_normalization (centre a) c m (scale a) ω (γ := M.gamma) (C := 1) (P a))
  simp_rw [hnorm]

end AnomalousScaling.TwoLevel
