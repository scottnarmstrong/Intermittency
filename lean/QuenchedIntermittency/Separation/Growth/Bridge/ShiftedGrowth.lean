module

public import QuenchedIntermittency.Separation.Growth.Errors.Amplitude
public import QuenchedIntermittency.Separation.Growth.Errors.Coefficients
public import QuenchedIntermittency.Separation.CameronMartin.Shift
public import QuenchedIntermittency.Separation.DirField.Strain
public import AnomalousScaling.Exports.CutoffP3
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.cutoffSum
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.TwoLevel.ChainA.Cubes
public import IntermittentField.Frozen.Defs.structureFn
import QuenchedIntermittency.Separation.Growth.Main.ShiftedField
import QuenchedIntermittency.Separation.Growth.Symmetric.ShiftedGrowth

/-! # The joint shifted growth and structure function bounds

Proposition 10.3 of *Quenched intermittency* (`08-separation.tex:57–75`), with the Cameron–Martin
direction of Lemma 10.2 and the common background event of Lemma 10.1. It follows from the, which
has the larger exponent.
-/

public section

open Filter MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- Proposition 10.3(a,b). On the background event the shifted affine Dirichlet solution
has a large central-cell mean gradient. The unshifted annealed structure function has
the finite-depth lower bound with the same constants. -/
theorem qib2_shifted_growth_and_structureFn_lower_bound (d : ℕ) (hd : 2 ≤ d)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ cG : ℝ, 0 < cG → ∀ rstar : ℕ,
    ∃ (c : ℝ) (r₀ Ls Ds : ℤ) (Kmin : ℝ)
      (_hr₀ : 0 < r₀) (_hLs : 0 < Ls) (_hDs : 0 < Ds),
      0 < c ∧ (rstar : ℤ) ≤ r₀ ∧ 1 ≤ Kmin ∧
      ∃ C : ℝ, 0 < C ∧
      ∃ (direction : ∀ Mg : ABKModel d, IsShellModel Mg Mg.gamma cG → IsRotationInvariant Mg →
        IsCentredGaussianProcess qicm_coord Mg.P.toMeasure → ShellField d),
      ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1,
      ∀ K : ℝ, Kmin ≤ K → ∀ Cmol : ℝ, 0 ≤ Cmol →
      ∃ γK : ℝ, 0 < γK ∧ γK ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γK →
      ∀ M Mg : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (hMg : IsShellModel Mg γ cG) (hRotg : IsRotationInvariant Mg)
        (hGauss : IsCentredGaussianProcess qicm_coord Mg.P.toMeasure),
      ∀ (R : Measure (ℤ → ShellField d)) (_ : IsProbabilityMeasure R),
      M.P.toMeasure = (Mg.P.toMeasure.prod R).map (fun pair ↦ qicm_addShells pair.1 pair.2) →
      let P₀ := (ShellField.zeroShellLaw Mg.P).toMeasure
      let f := direction Mg ⟨rfl, hMg.2⟩ hRotg hGauss
        ∃ (Z : ShellField d → ℝ)
          (hZ : MemLp Z 2 P₀),
          hZ.toLp Z ∈ qicm_gaussianSpace qicm_shellCoord P₀ ∧
          (∫ j, Z j ^ 2 ∂P₀) = 1 ∧
          (∀ x i m, f x i m = ∫ j, j x i m * Z j ∂P₀) ∧
          tsupport (fun x ↦ f x) ⊆ cube (0 : Vec d) (r₀ + 2) ∧
          (∀ x, shellWeight 0 f x ≤ C) ∧
          (∀ (L : ℤ) (_hL : r₀ + 3 ≤ L) (ξ : Vec d),
            ∃ w : H10Function (cube (0 : Vec d) L),
              IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
                w.toH1Function (fun x ↦ matVecMul (f x) ξ) ∧
              cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤
                C * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) * vecNorm ξ ∧
              ∀ (J : ℤ) (_hJ : 2 ≤ J),
                let V := cube (0 : Vec d) (-J)
                let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1
                  (chainA_cube_subset (0 : Vec d) (show -J ≤ L by omega))
                vecNorm (affineSlope V (cube_isDomain (0 : Vec d) (-J))
                  (u.memL2.toLp u.toFun) - matVecMul (qidirB_strain d cG) ξ) +
                  affineExcessScaled (-J) V u.toFun ≤
                  C * ((3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) *
                    vecNorm ξ) ∧
          ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
          ∀ (m : ℤ) (hdepth : Ls + 2 + Ds ≤ m - n),
            let S := qigrowA_count n m Ls Ds
            let I := qigrowA_prefix n m Ls Ds S
            let U := cube (0 : Vec d) m
            (∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧
              ENNReal.ofReal (Real.exp (-B * ((m : ℝ) - n + 1))) ≤ M.P.toMeasure G ∧
              ∀ ω ∈ G,
                (∀ (l ell : ℤ) (i j : Fin d),
                  TendstoUniformlyOn
                    (fun q x ↦ Cutoff.finiteLowerCutoff l q ω x i j)
                    (fun x ↦ cutoffSum l ω x i j) atTop (cube (0 : Vec d) ell)) ∧
                (∀ r : ℤ, n ≤ r → r ≤ m →
                  homogErrorS (1 / 64) 1 0 r (qibTilde M.nu ω m r) (sigmaBar M r) ≤ B * Real.sqrt γ) ∧
                (∀ k : ℤ, n ≤ k → k ≤ m → countShellSup γ k (cube 0 k) (ω k) ≤ ENNReal.ofReal B) ∧
                (∃ u : H1Function U,
                  IsDivFormWeakSolutionOn
                    (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x) U u 0 ∧
                  ∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U]
                    fun x ↦ u.toFun x - vecDot (basisVec 0) x) ∧
                ∀ u : H1Function U,
                  IsDivFormWeakSolutionOn
                    (fun x ↦ coeffField M.nu m ω x + qigrowA_shiftSum γ f K I x) U u 0 →
                  (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U]
                    fun x ↦ u.toFun x - vecDot (basisVec 0) x) →
                  1 / 4 * Real.exp (c * K * Real.sqrt γ * (S : ℝ)) ≤
                    vecNorm (volumeAverageVec (cube 0 n) u.grad)) ∧
            (∀ p : ℝ, 2 ≤ p → ∀ e' : Vec d, vecNorm e' = 1 →
              let N : ℝ := (m : ℝ) - n
              ENNReal.ofReal ((4 * Real.sqrt (d : ℝ)) ^ (-p) *
                (3 : ℝ) ^ (-((d : ℝ) * (N - 2))) *
                Real.exp ((c * p * K * Real.sqrt γ - K ^ 2) * (S : ℝ) - 2 * B * (N + 1))) ≤
                structureFn M e' p m n (by omega)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨B, hB, h⟩ := qib2_shifted_growth_and_structureFn_lower_bound_v2 d hd cstar _hcstar
  refine ⟨B, hB, fun cG hcG rstar ↦ ?_⟩
  obtain ⟨c, r₀, Ls, Ds, Kmin, hr₀, hLs, hDs, hc, hr, hK, C, hC, direction, h⟩ := h cG hcG rstar
  refine ⟨c, r₀, Ls, Ds, Kmin, hr₀, hLs, hDs, hc, hr, hK, C, hC, direction, ?_⟩
  intro κ hκ K hK' Cmol hCmol
  obtain ⟨γK, hγK, hγK₁, h⟩ := h κ hκ K hK' Cmol hCmol
  refine ⟨γK, hγK, hγK₁, ?_⟩
  intro γ hγ hγ' M Mg hM hRot hMg hRotg hGauss R hR hlaw
  obtain ⟨Z, hZ, hZG, hZ₂, hcov, hsupp, hf, hw, h⟩ :=
    h γ hγ hγ' M Mg hM hRot hMg hRotg hGauss R hR hlaw
  refine ⟨Z, hZ, hZG, hZ₂, hcov, hsupp, hf, hw, fun n hmol m hdepth ↦ ?_⟩
  obtain ⟨ha, hb⟩ := h n hmol m hdepth
  refine ⟨ha, fun p hp e' he' ↦ le_trans ?_ (hb p hp e' he')⟩
  have hS : (0 : ℝ) ≤ (qigrowA_count n m Ls Ds : ℝ) := by
    have := (qigrowC_active_indices hLs.le hDs hdepth).1
    exact_mod_cast (show 0 ≤ qigrowA_count n m Ls Ds by omega)
  have hN : (0 : ℝ) ≤ (m : ℝ) - n + 1 := by exact_mod_cast (show 0 ≤ m - n + 1 by omega)
  have h₁ := mul_nonneg (sq_nonneg K) hS
  have h₂ := mul_nonneg (zero_le_one.trans hB) hN
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  linarith only [h₁, h₂]

end QuenchedIntermittency.Separation
