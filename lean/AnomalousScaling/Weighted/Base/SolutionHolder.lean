module

public import AnomalousScaling.Weighted.Base.OscillationBox
public import AnomalousScaling.Weighted.Base.HolderBox

/-!
# Deterministic interior Hölder estimate at a bottom window

The Campanato readout for normalized solutions in AZ Lemma 14.4, in the window coordinates.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- Good-scale errors bound the Hölder seminorm uniformly over normalized solutions. -/
theorem exists_baseSolution_holder_on_interior_cube (d : ℕ) [NeZero d] {cstar E : ℝ}
    (hcstar : 0 < cstar) (hE : 0 < E) :
    ∃ γ₀ > 0, ∃ csep ∈ Set.Ioc (0 : ℝ) 1, ∃ C ≥ 1,
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (h : ℕ), 2 ≤ h → ∀ Cδ : ℝ, 1 ≤ Cδ →
      ∀ {k l : ℤ}, l - 2 ≤ k → k ≤ l - 1 →
      ∀ (η : Cutoff.CutoffSample d) (depth Z : ℕ), BaseScalesGood M l (csep / h) η Z →
      ∀ (a : CoeffField d), IsUniformlyElliptic (cube (0 : Vec d) l) a →
      ∀ (H : Vec d → ℤ → Mat d), (∀ z i, matTranspose (H z i) = -(H z i)) →
      (∀ j ≤ l - 1, ∀ v ∈ latticeCubeSet d (j - 1) k,
        let z := triadicLatticePoint (j - 1) v
        ∀ i ∈ Finset.Icc j (l - 1), i ≤ l - (depth : ℤ) →
          η ∈ baseLocalGood M l (csep / h) i z →
          homogErrorS (1 / 32) 1 z i (fun x ↦ a x - H z i) (sigmaBar M i) ≤ E * (csep / h)) →
      ∀ (g : Vec d → Vec d), MemVectorL2 (cube 0 l) g →
      ∀ (u : H1Function (cube 0 l)), IsDivFormWeakSolutionOn a (cube 0 l) u g →
      normalizedSize (sigmaBar M) Cδ l (cube 0 l) u.toFun g ≤ 1 →
      ∃ f : Vec d → ℝ, f =ᵐ[volume.restrict (cube (0 : Vec d) k)] u.toFun ∧
        HolderSeminormBoundOn (cube (0 : Vec d) k) (1 - (h : ℝ)⁻¹)
          (C * Real.exp (C * ((depth : ℝ) + Z)) * (3 : ℝ) ^ ((h : ℝ)⁻¹ * l)) f := by
  obtain ⟨γ₀, hγ₀, csep, hcsep, A, hA, hosc⟩ :=
    exists_baseOscillation_on_interior_cube d hcstar hE
  obtain ⟨B, hB, hholder⟩ := exists_baseHolder_on_interior_cube d
  let C := B * A
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hB hA
  refine ⟨γ₀, hγ₀, csep, hcsep, C, hC, ?_⟩
  intro γ M hM hγ h hh Cδ hCδ k l hk₀ hk₁ η depth Z hZ a ha H hH herr g hg u hu hN
  let β := (h : ℝ)⁻¹
  let K := A * Real.exp (A * ((depth : ℝ) + Z))
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans hA) (Real.exp_nonneg _)
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hβ' : β ≤ 1 / 2 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hh)).trans_eq (by norm_num)
  obtain ⟨f, hf, hhold⟩ := hholder l k hk₀ hk₁ u.toFun u.memL2 hβ hβ' hK fun j hj q hq ↦ by
    have hq' : q ∈ latticeCubeSet d (j - 1) (l - 1) := by
      change triadicLatticePoint (j - 1) q ∈ openCubeSet (originCube d (l - 1))
      change triadicLatticePoint (j - 1) q ∈ openCubeSet (originCube d k) at hq
      rw [mem_openCubeSet_originCube_iff] at hq ⊢
      have hb := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk₁
      exact fun i ↦ ⟨by linarith only [(hq i).1, hb], by linarith only [(hq i).2, hb]⟩
    have ht := hosc γ M hM hγ h hh Cδ hCδ (show j < l by omega) η depth Z hZ q hq' a ha
      (H (triadicLatticePoint (j - 1) q)) (hH _) (herr j hj q hq) g hg u hu hN
    simpa only [β, K, div_eq_mul_inv, mul_comm ((h : ℝ)⁻¹)] using ht
  refine ⟨f, hf, hhold.mono_const ?_⟩
  rw [show B * K = C * Real.exp (A * ((depth : ℝ) + Z)) by dsimp only [C, K]; ring]
  gcongr
  exact le_mul_of_one_le_left (zero_le_one.trans hA) hB

end AnomalousScaling.Weighted
