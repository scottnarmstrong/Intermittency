module

public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Sample
public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Constants
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# The response to the active field

The splitting `ψ = ψ_det + ψ_fl + ψ_c` of Step D6.1 of *Quenched intermittency*
(`sections/13-bshells.tex:266–267`). The functions `ψ_det` and `ψ_fl` are read off at scales `r`,
`r - J + 2` and `r - J`. The function `ψ_c` is small in `L²` and is treated as part of the
remainder.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.Root AnomalousScaling.TwoLevel
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.ShellQuadrupole

namespace QuenchedIntermittency.QuadrupoleGrowth

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem originSlope_add {l : ℤ} {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) l)))
    (hg : MemLp g 2 (volume.restrict (cube (0 : Vec d) l))) :
    originSlope l (fun x ↦ f x + g x) = originSlope l f + originSlope l g := by
  rw [originSlope_eq hf, originSlope_eq hg]
  refine (originSlope_eq (hf.add hg)).trans ?_
  exact (congrArg _ (MemLp.toLp_add hf hg)).trans
    ((osa_isLinearMap_affineSlope (cube_isDomain (0 : Vec d) l)).map_add _ _)

omit [NeZero d] in
private theorem originSlope_le {l : ℤ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) l))) :
    vecNorm (originSlope l f) ≤ 14 * cubeOscillation (cube 0 l) l f := by
  rw [originSlope_eq hf]
  exact osa_vecNorm_affineSlope_le 0 l hf

omit [NeZero d] in
private theorem osc_add_le {l : ℤ} {f g : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) l)))
    (hg : MemLp g 2 (volume.restrict (cube (0 : Vec d) l))) :
    cubeOscillation (cube (0 : Vec d) l) l (fun x ↦ f x + g x) ≤
      cubeOscillation (cube 0 l) l f + cubeOscillation (cube 0 l) l g := by
  have h0 : MemLp (0 : Vec d → ℝ) 2 (volume.restrict (cube (0 : Vec d) l)) := MemLp.zero
  have h1 := osa_cubeOscillation_sub_le 0 l h0 hg
  have h2 := osa_cubeOscillation_sub_le 0 l hf (h0.sub hg)
  have h3 : cubeOscillation (cube (0 : Vec d) l) l (0 : Vec d → ℝ) = 0 := by
    simp [cubeOscillation, normalizedL2On, volumeAverage]
  rw [h3, zero_add] at h1
  have e : (fun y ↦ f y - ((0 : Vec d → ℝ) - g) y) = fun x ↦ f x + g x := by
    funext x
    simp only [Pi.sub_apply, Pi.zero_apply]
    ring
  rw [e] at h2
  exact h2.trans (add_le_add_right h1 _)

omit [NeZero d] in
private theorem totalField_split {ω : ℤ → ShellField d} (hω : Cutoff.LowerTailGood ω)
    (f : Vec d → Mat d) (γ : ℝ) {s r : ℤ} (hs : s ≤ r) (m : ℤ) (ξ x : Vec d) :
    matVecMul (totalField ω s r m x) ξ =
      (matVecMul (meanShells f γ s r x) ξ + matVecMul (fluctuation ω f γ s r x) ξ) +
        matVecMul (centeredField ω r m x) ξ := by
  have h : totalField ω s r m x =
      (meanShells f γ s r x + fluctuation ω f γ s r x) + centeredField ω r m x := by
    rw [totalField, shellBand_apply_of_good hω hs, fluctuation, meanShells,
      Finset.sum_sub_distrib, add_sub_cancel]
  rw [h]
  exact (Matrix.add_mulVec _ _ _).trans (congrArg (· + _) (Matrix.add_mulVec _ _ _))

private theorem exists_centered_part (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ B σ : ℝ), γ ≤ 1 / 2 → 0 ≤ B → 0 < σ → ∀ (r m : ℤ), r ≤ m →
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      (∀ k, r < k → k ≤ m → shellSize γ k (cube (0 : Vec d) r) (ω k) ≤ ENNReal.ofReal B) →
      ∀ ξ : Vec d, ∃ ψ : H10Function (cube (0 : Vec d) r),
        IsPoisson σ ψ (fun x ↦ matVecMul (centeredField ω r m x) ξ) ∧
        (3 : ℝ) ^ (-r) * normalizedL2On (cube 0 r) ψ.toH1Function.toFun ≤
          C * (B * ((3 : ℝ) ^ (γ * (r : ℝ)) / σ) * vecNorm ξ) := by
  obtain ⟨C, hC, hval⟩ := exists_value_bound d
  refine ⟨C * (3 * √d), by positivity, ?_⟩
  intro γ B σ hγ hB hσ r m hrm ω hω hsh ξ
  have hmem := memVectorL2_field (fun i j ↦ (contDiff_centeredField ω r m i j).continuous) r ξ
  obtain ⟨ψ, hψ⟩ := exists_isPoisson hσ hmem
  have hξ := vecNorm_nonneg ξ
  have h := hval σ (3 * √d * B * (3 : ℝ) ^ (γ * (r : ℝ)) * vecNorm ξ) hσ (by positivity) r ψ _ hψ
    hmem fun x hx ↦ (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
      (mul_le_mul_of_nonneg_right (centeredField_le hγ hB hrm hω hsh hx) hξ)
  refine ⟨ψ, hψ, h.trans_eq ?_⟩
  rw [div_eq_mul_inv]
  ring

/-- **The response to `𝐊_tot ξ`.** With `N = |ξ|`, `x_L = β L √γ`, `y = √(JLγ)` and
`μ = η₀ G`, where `G` is the coefficient of (e.bsD.quad) and `η₀ = (c_*)^{-1/2} √γ`. -/
theorem exists_total_response (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (Csh Cfl Cerr : ℝ) (hCsh : 0 ≤ Csh) (hCfl : 0 ≤ Cfl) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ →
      γ ≤ 1 / 4 → ∀ (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M),
      let ρ := ShellField.zeroShellLaw M.P
      have hρ : IsModelZeroShellLaw cstar ρ := ⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩
      ∀ β : ℝ, 0 < β → β ≤ 1 / 4 → ∀ r₀ J L : ℕ,
      quadR₀ d ≤ r₀ → quadJ₀ d + 4 ≤ J → r₀ + quadM d + J + 2 ≤ L →
      ∀ Z : Finset (Fin d → ℤ),
      (∀ z, z ∈ Z ↔ siteCell z ⊆ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) →
      ∀ f : Vec d → Mat d, IsTiltMean M β Z f →
      ∀ (n m : ℤ) (ω : ℤ → ShellField d), GoodSample M ω f γ n m L J Csh Cfl Cerr →
      ∀ r, n ≤ r → r ≤ m →
      let σ := sigmaBar M (r - 3 * L - 3)
      let η₀ := (√cstar)⁻¹ * √γ
      |(3 : ℝ) ^ (γ * (r : ℝ)) / σ - η₀| ≤ 1 / 100 * η₀ →
      ∀ ξ : Vec d,
      let N := vecNorm ξ
      let x := growthScale β L γ
      let y := √(J * L * γ)
      let G := tiltGain d (β * integratedCovariance ρ hρ) r₀ J L
      ∃ ψ ψ' ψc : H1Function (cube (0 : Vec d) r),
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube 0 r) ψ
          (fun x ↦ matVecMul (totalField ω (r - 3 * L - 3) r m x) ξ) ∧
        (∀ x, ψ.toFun x = ψ'.toFun x + ψc.toFun x) ∧
        (3 : ℝ) ^ (-r) * normalizedL2On (cube 0 r) ψc.toFun ≤ C * √(L * γ) * N ∧
        cubeOscillation (cube 0 r) r ψ'.toFun ≤ C * (x + y) * N ∧
        affineExcessScaled (r - J + 2) (cube 0 (r - J + 2)) ψ'.toFun ≤ C * (x + y) * N ∧
        affineExcessScaled (r - J) (cube 0 (r - J)) ψ'.toFun ≤ C * (x + y) * N ∧
        vecNorm (originSlope (r - J) ψ'.toFun) ≤ C * (J * x + y) * N ∧
        vecNorm (originSlope (r - J) ψ'.toFun - (η₀ * G) • matVecMul (quadStrain d) ξ) ≤
          C * ((1 + (β ^ 2 * J + ((3 : ℝ) ^ r₀)⁻¹ + (J : ℝ) ^ 2 / L + γ * J * (L + J))) * x + y) * N +
            1 / 100 * |η₀ * G| * N := by
  obtain ⟨C₃, hC₃, hmean⟩ := exists_mean_response d hd
  obtain ⟨Cc, hCc, hcent⟩ := exists_centered_part d
  set q := (√cstar)⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 (Real.sqrt_pos.2 hcstar.1)
  set P := 9 * √((9 : ℝ) ^ d) with hP
  have hP0 : 0 ≤ P := by positivity
  set a₁ := 2 * q * C₃ with ha₁
  set a₂ := (d : ℝ) * Cfl with ha₂
  set a₃ := Cc * Csh * (2 * q) with ha₃
  have h1 : 0 < a₁ := by positivity
  have h2 : 0 ≤ a₂ := by positivity
  have h3 : 0 ≤ a₃ := by positivity
  refine ⟨a₁ * (1 + P) + 14 * a₂ + a₃, by positivity, ?_⟩
  intro γ hγ hγ4 M hM hRot ρ hρ β hβ hβ4 r₀ J L hr₀ hJ hL Z hZ f hf n m ω hgood r hnr hrm σ η₀ hη ξ
    N x y G
  have hσ : 0 < σ := (Annealed.sigmaBar M _).2
  have hN : 0 ≤ N := vecNorm_nonneg ξ
  have hx : 0 ≤ x := by simp only [x, growthScale]; positivity
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hs := Real.sqrt_nonneg γ
  have hl0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set η := (3 : ℝ) ^ (γ * (r : ℝ)) / σ with hηdef
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 2 * q * √γ := by
    have := (abs_le.1 hη).2
    have h4 : 0 ≤ q * √γ := by positivity
    simp only [η₀] at this
    linarith only [this, h4]
  -- the three parts
  obtain ⟨ψd, d0, d1, d2, d3⟩ := hmean cstar hcstar γ hγ hγ4 M hM hRot β hβ hβ4 r₀ J L hr₀ hJ hL Z hZ
    f hf r σ hσ ξ
  obtain ⟨g, hg⟩ := hf.exists_shellField hM.2.2 hβ.le (by linarith only [hβ4])
  have hfcont (i j : Fin d) : Continuous fun x ↦ f x i j := by
    rw [hg]
    open scoped Matrix.Norms.Elementwise in
    exact (ShellField.contDiff_two g).continuous.matrix_elem i j
  have hflcont (i j : Fin d) :
      Continuous fun x ↦ fluctuation ω f γ (r - 3 * L - 3) r x i j := by
    simp only [fluctuation, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine continuous_finsetSum _ fun k _ ↦ Continuous.sub ?_
      (continuous_const.mul ((hfcont i j).comp (continuous_const_smul _)))
    open scoped Matrix.Norms.Elementwise in
    exact (ShellField.contDiff_two (ω k)).continuous.matrix_elem i j
  have hmcont (i j : Fin d) : Continuous fun x ↦ meanShells f γ (r - 3 * L - 3) r x i j := by
    simp only [meanShells, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((hfcont i j).comp (continuous_const_smul _))
  obtain ⟨ψf, f0, f1⟩ := exists_linear_response hσ
    (T := ({r - (J : ℤ), r - J + 2, r} : Set ℤ)) (B := Cfl * y)
    (by rintro l (rfl | rfl | rfl) <;> omega) hflcont (hgood.fluct r hnr hrm) ξ
  obtain ⟨ψc, c0, c1⟩ := hcent γ (Csh * √L) σ (by linarith only [hγ4]) (by positivity) hσ r m hrm ω
    hgood.lowerTail (fun k hk hkm ↦ hgood.shell_le hnr k (by omega) hkm) ξ
  have hmem (l : ℤ) (hl : l ≤ r) (w : H10Function (cube (0 : Vec d) r)) :
      MemLp w.toH1Function.toFun 2 (volume.restrict (cube (0 : Vec d) l)) :=
    w.toH1Function.memL2.mono_measure (Measure.restrict_mono (compare_cube_mono 0 hl) le_rfl)
  -- the fluctuations
  have fb (l : ℤ) (hl : l ∈ ({r - (J : ℤ), r - J + 2, r} : Set ℤ)) :
      cubeOscillation (cube 0 l) l ψf.toH1Function.toFun ≤ a₂ * y * N :=
    (f1 l hl).trans_eq (by rw [ha₂]; ring)
  have fJ := fb (r - J) (Or.inl rfl)
  have fJ2 := fb (r - J + 2) (Or.inr (Or.inl rfl))
  have fr := fb r (Or.inr (Or.inr rfl))
  have fe (l : ℤ) := affineExcessScaled_le_osc l (cube (0 : Vec d) l) ψf.toH1Function.toFun
  -- the mean part
  have mb (X Y : ℝ) (hX : 0 ≤ X) (hXY : X * √γ = Y) : η * (C₃ * X * N) ≤ a₁ * Y * N := by
    calc _ ≤ 2 * q * √γ * (C₃ * X * N) := mul_le_mul_of_nonneg_right hη1 (by positivity)
      _ = _ := by rw [ha₁, ← hXY]; ring
  have db : η * (C₃ * β * L * N) ≤ a₁ * x * N := by
    have := mb (β * L) x (by positivity) rfl
    linarith only [this]
  have dosc0 : 0 ≤ cubeOscillation (cube (0 : Vec d) r) r ψd.toH1Function.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  have dexc0 := affineExcessScaled_nonneg' (r - J + 2) (cube (0 : Vec d) (r - J + 2))
    ψd.toH1Function.toFun
  have dJ := excess_le_parent (r - J) (hmem (r - J + 2) (by omega) ψd)
  rw [← hP] at dJ
  have dJ' : affineExcessScaled (r - J) (cube (0 : Vec d) (r - J)) ψd.toH1Function.toFun ≤
      P * (a₁ * x * N) :=
    dJ.trans (mul_le_mul_of_nonneg_left (by linarith only [d1, db, dosc0]) hP0)
  have p1 : 0 ≤ a₁ * x * N := by positivity
  have p2 : 0 ≤ a₂ * y * N := by positivity
  have p3 : 0 ≤ a₁ * y * N := by positivity
  have p4 : 0 ≤ a₂ * x * N := by positivity
  have p5 : 0 ≤ a₃ * x * N := by positivity
  have p6 : 0 ≤ a₃ * y * N := by positivity
  have p7 : 0 ≤ P * (a₁ * x * N) := by positivity
  have p8 : 0 ≤ P * (a₁ * y * N) := by positivity
  refine ⟨((ψd + ψf) + ψc).toH1Function, (ψd + ψf).toH1Function, ψc.toH1Function, ?_, fun _ ↦ rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (d0.add f0 (memVectorL2_field hmcont r ξ) (memVectorL2_field hflcont r ξ)).add c0
      ((memVectorL2_field hmcont r ξ).add (memVectorL2_field hflcont r ξ))
      (memVectorL2_field (fun i j ↦ (contDiff_centeredField ω r m i j).continuous) r ξ)
    have e : (fun x ↦ matVecMul (totalField ω (r - 3 * L - 3) r m x) ξ) = _ :=
      funext (totalField_split hgood.lowerTail f γ (by omega : r - 3 * (L : ℤ) - 3 ≤ r) m ξ)
    rw [e]
    exact h
  · refine c1.trans ?_
    have e1 : √(L * γ) = √L * √γ := Real.sqrt_mul (Nat.cast_nonneg L) γ
    have e2 : Cc * (Csh * √L * η * N) ≤ a₃ * √(L * γ) * N := by
      have := mul_le_mul_of_nonneg_left hη1 (by positivity : 0 ≤ Cc * Csh * √L * N)
      rw [e1, ha₃]
      linarith only [this]
    have e3 : 0 ≤ (a₁ * (1 + P) + 14 * a₂) * √(L * γ) * N := by positivity
    linarith only [e2, e3]
  · refine (osc_add_le (hmem r le_rfl ψd) (hmem r le_rfl ψf)).trans ?_
    linarith only [d1, db, dexc0, fr, p1, p2, p3, p4, p5, p6, p7, p8]
  · refine (excess_add_le_add _ (hmem _ (by omega) ψd) (hmem _ (by omega) ψf)).trans ?_
    linarith only [d1, db, dosc0, fJ2, fe (r - J + 2), p1, p2, p3, p4, p5, p6, p7, p8]
  · refine (excess_add_le_add _ (hmem _ (by omega) ψd) (hmem _ (by omega) ψf)).trans ?_
    linarith only [dJ', fJ, fe (r - J), p1, p2, p3, p4, p5, p6, p7, p8]
  · have e := originSlope_add (hmem (r - J) (by omega) ψd) (hmem (r - J) (by omega) ψf)
    have e1 := chain_vecNorm_add_le (originSlope (r - J) ψd.toH1Function.toFun)
      (originSlope (r - J) ψf.toH1Function.toFun)
    rw [← e] at e1
    have e2 := originSlope_le (hmem (r - J) (by omega) ψf)
    have e3 := mb (β * J * L) (J * x) (by positivity) (by simp only [x, growthScale]; ring)
    refine e1.trans ?_
    have e4 : 0 ≤ (a₁ * P + 14 * a₂ + a₃) * (J * x) * N := by positivity
    linarith only [d2, e2, e3, e4, fJ, p3, p6, p8]
  · have e := originSlope_add (hmem (r - J) (by omega) ψd) (hmem (r - J) (by omega) ψf)
    set T := matVecMul (quadStrain d) ξ
    have e0 : originSlope (r - J) (ψd + ψf).toH1Function.toFun - (η₀ * G) • T =
        (originSlope (r - J) ψd.toH1Function.toFun - η • G • T) +
          (originSlope (r - J) ψf.toH1Function.toFun + ((η - η₀) * G) • T) := by
      refine (congrArg (· - (η₀ * G) • T) e).trans ?_
      module
    have e1 := chain_vecNorm_add_le (originSlope (r - J) ψd.toH1Function.toFun - η • G • T)
      (originSlope (r - J) ψf.toH1Function.toFun + ((η - η₀) * G) • T)
    have e1' := chain_vecNorm_add_le (originSlope (r - J) ψf.toH1Function.toFun)
      (((η - η₀) * G) • T)
    have e2 := originSlope_le (hmem (r - J) (by omega) ψf)
    have e5 : vecNorm (((η - η₀) * G) • T) ≤ 1 / 100 * |η₀ * G| * N := by
      have hη₀ : 0 ≤ η₀ := by positivity
      rw [chain_vecNorm_smul, abs_mul, abs_mul, abs_of_nonneg hη₀]
      calc _ ≤ 1 / 100 * η₀ * |G| * N :=
            mul_le_mul (mul_le_mul_of_nonneg_right hη (abs_nonneg G)) (vecNorm_quadStrain_le hd ξ)
              (vecNorm_nonneg _) (by positivity)
        _ = _ := by ring
    set R := β ^ 2 * J + ((3 : ℝ) ^ r₀)⁻¹ + (J : ℝ) ^ 2 / L + γ * J * (L + J) with hR
    have hR0 : 0 ≤ R := by positivity
    have e3 := mb (β * (L + β ^ 2 * J * L + ((3 : ℝ) ^ r₀)⁻¹ * L + J ^ 2 + γ * J * L * (L + J)))
      ((1 + R) * x) (by positivity) (by
        simp only [x, growthScale, hR]
        field_simp
        ring)
    rw [e0]
    have e4 : 0 ≤ (a₁ * P + 14 * a₂ + a₃) * ((1 + R) * x) * N := by positivity
    linarith only [d3, e1, e1', e2, e3, e4, e5, fJ, p3, p6, p8]

end QuenchedIntermittency.QuadrupoleGrowth
