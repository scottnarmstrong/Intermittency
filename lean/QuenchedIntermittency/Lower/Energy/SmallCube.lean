module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
public import IntermittentField.Inviscid.Bridge.Diffusivity
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Weighted.Basic.Homogeneity
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Cell.Cover
import SpontaneousStochasticity.CutoffRegularity.Regularity

/-! # Energy on small cubes (Lemma 7.1, `05-lower.tex:5-16`)

The constants `kC, C₁, C_reg` are those of SS Proposition 2.2 (`cutoff_regularity`), and
`X_l(z, α; ν)` is the SS depth `literalCutoffDepth` of SS (3.29), here at `ν = M.nu`. The local
estimate is SS (2.5) at the cutoff `l` with zero right side; the energy of `F(z + □_l, ξ, 0; a_l)`
on the whole cube is the last display of AZ Lemma 5.7(a) at `t = 1/16`. -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open SpontaneousStochasticity SpontaneousStochasticity.CutoffRegularity IntermittentField

namespace QuenchedIntermittency

/-- The tail `C_reg exp(-(1-α)²(j - C_reg)/(C_reg γ))` of the SS depth is at most
`C_reg e^{2 C_reg} e^{-2j}` once `(1-α)² ≥ 2 C_reg γ`; for `j < C_reg` the bound exceeds one. -/
private theorem qienergy_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℕ} {Creg γ α : ℝ} (hCreg : 1 ≤ Creg) (hγ : 0 < γ)
    (hα : 2 * Creg * γ ≤ (1 - α) ^ 2) (j : ℕ)
    (h : P {ω | j ≤ X ω} ≤ ENNReal.ofReal (Creg * Real.exp
      (-((1 - α) ^ 2 * ((j : ℝ) - Creg)) / (Creg * γ)))) :
    P {ω | j ≤ X ω} ≤
      ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j))) := by
  rcases lt_or_ge (j : ℝ) Creg with hj | hj
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [mul_assoc, ← Real.exp_add]
    exact one_le_mul_of_one_le_of_one_le hCreg (Real.one_le_exp (by linarith only [hj]))
  · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (zero_le_one.trans hCreg)
    rw [div_le_iff₀ (mul_pos (zero_lt_one.trans_le hCreg) hγ)]
    linarith only [mul_le_mul_of_nonneg_right hα (sub_nonneg.2 hj)]

/-- The squared local energy bound, rescaled from normalized norms to the integral over a cube of
side `3^{l-j}`. -/
private theorem qienergy_scale {d : ℕ} {ν s N M R C α v : ℝ} {l j : ℤ} (hν : 0 ≤ ν)
    (hs : 0 ≤ s) (hN : 0 ≤ N)
    (h : Real.sqrt ν * N ≤
      C * (3 : ℝ) ^ ((1 - α) * (j : ℝ)) * (R * (Real.sqrt s * v)))
    (hM : M = N ^ 2) :
    ((3 : ℝ) ^ (l - j)) ^ d * (ν * M) ≤
      C ^ 2 * (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * α) * (j : ℝ)) * (3 : ℝ) ^ ((d : ℝ) * (l : ℝ)) *
        s * R ^ 2 * v ^ 2 := by
  subst hM
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hN) h 2
  rw [mul_pow, Real.sq_sqrt hν, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs] at hsq
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
  have hpow : ((3 : ℝ) ^ (l - j)) ^ d * ((3 : ℝ) ^ ((1 - α) * (j : ℝ))) ^ 2 =
      (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * α) * (j : ℝ)) * (3 : ℝ) ^ ((d : ℝ) * (l : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast h3.le, ← Real.rpow_mul_natCast h3.le,
      ← Real.rpow_add h3, ← Real.rpow_add h3]
    congr 1
    push_cast
    ring
  linear_combination (C ^ 2 * R ^ 2 * s * v ^ 2) * hpow

/-- **Energy on small cubes** (Lemma 7.1, `05-lower.tex:5-16`, (e.low.energy)). There are the
constants `kC, C₁, C_reg` of SS Proposition 2.2, `C_α = max {C_reg, √(2 C_reg)}` and `γ_SS` with
`C_α √γ_SS ≤ 1/8` such that, for `γ ≤ γ_SS`, every `α ∈ (0, 1 - C_α √γ]`, `z`, `l` and the SS depth
`X = X_l(z, α; ν)` (`ν = M.nu`): `X` is measurable, `P[X ≥ j] ≤ C_reg e^{2C_reg} e^{-2j}`, and
almost surely, for every `ξ`, every `x ∈ z + □_{l-1}` and every integer `j ≥ X`, the solution
`u = F(z + □_l, ξ, 0; a_l)` has
`∫_{x+□_{l-j}} ν|∇u|² ≤ C_reg² 3^{-(d-2+2α)j} |□_l| σ̄_l R² |ξ|²` with
`R = 1 + 2 ℰ_{1/16}(z + □_l; a_l, σ̄_l)`. (Here `X ≥ kC + 3 ≥ 1`.) -/
theorem qienergy_small_cube (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ (kC : ℕ) (C1 Creg Cα γSS : ℝ), 11 ≤ kC ∧ 2 ≤ C1 ∧ 1 ≤ Creg ∧
      Cα = max Creg (Real.sqrt (2 * Creg)) ∧ 0 < γSS ∧ γSS ≤ 1 / 32 ∧
      Cα * Real.sqrt γSS ≤ 1 / 8 ∧
      ∀ γ : ℝ, γ ≤ γSS → ∀ M : ABKModel d, ∀ hM : IsShellModel M γ cstar,
        ∀ α : ℝ, 0 < α → α ≤ 1 - Cα * Real.sqrt γ → ∀ (z : Vec d) (l : ℤ),
        let X := literalCutoffDepth (ivbridge_shellLaw M hM hc) ⟨M.nu, M.nu_pos⟩ C1 α kC l z
        Measurable X ∧
        (∀ j : ℕ, M.P.toMeasure {ω | j ≤ X ω} ≤
          ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j)))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, ∀ x ∈ cube z (l - 1), ∀ j : ℤ, (X ω : ℤ) ≤ j →
          let a := coeffField M.nu l ω
          let grad := solutionGrad (cube z l) (cube_isDomain z l) a
            (coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain z l).2.1) ξ 0
          let R := 1 + 2 * homogErrorS (1 / 16) 1 z l a (sigmaBar M l)
          IntegrableOn (fun y ↦ M.nu * vecNormSq (grad y)) (cube x (l - j)) ∧
            ∫ y in cube x (l - j), M.nu * vecNormSq (grad y) ≤
              Creg ^ 2 * (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * α) * (j : ℝ)) *
                (3 : ℝ) ^ ((d : ℝ) * (l : ℝ)) * sigmaBar M l * R ^ 2 * vecNormSq ξ := by
  obtain ⟨kC, C1, Creg, γ0, hkC, hC1, hCreg, hγ0, hγ32, -, hmain⟩ := cutoff_regularity d cstar hc
  set Cα := max Creg (Real.sqrt (2 * Creg)) with hCαdef
  have hCα : 0 < Cα := zero_lt_one.trans_le (hCreg.trans (le_max_left _ _))
  have hCα2 : 2 * Creg ≤ Cα ^ 2 := by
    refine (Real.sq_sqrt (by linarith only [hCreg])).symm.trans_le ?_
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have h8 : 0 < (8 * Cα)⁻¹ := inv_pos.2 (by positivity)
  refine ⟨kC, C1, Creg, Cα, min γ0 ((8 * Cα)⁻¹ ^ 2), hkC, hC1, hCreg, rfl,
    lt_min hγ0 (pow_pos h8 2), (min_le_left _ _).trans hγ32, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq
      (Real.sqrt_sq h8.le)) hCα.le).trans_eq ?_
    field_simp
  intro γ hγ M hM α hα hα1 z l X
  obtain rfl : M.gamma = γ := hM.1
  have hγpos : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hαC : α ≤ 1 - Creg * Real.sqrt M.gamma := hα1.trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) _)
  obtain ⟨-, -, hXm, -, htail, hae⟩ := hmain (ivbridge_shellLaw M hM hc)
    (hγ.trans (min_le_left _ _)) l z ⟨M.nu, M.nu_pos⟩ α hα hαC
  have hα2 : 2 * Creg * M.gamma ≤ (1 - α) ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hCα.le (Real.sqrt_nonneg M.gamma))
      (show Cα * Real.sqrt M.gamma ≤ 1 - α by linarith only [hα1]) 2
    rw [mul_pow, Real.sq_sqrt hγpos.le] at h
    exact (mul_le_mul_of_nonneg_right hCα2 hγpos.le).trans h
  refine ⟨hXm, fun j ↦ qienergy_tail M.P.toMeasure hCreg hγpos hα2 j (htail j), ?_⟩
  filter_upwards [hae] with ω ⟨_, hj, H⟩ ξ x hx j hXj a grad R
  -- the cubes
  have h1X : 1 ≤ X ω := by
    simp only [X, literalCutoffDepth]
    split_ifs <;> omega
  have hj1 : 1 ≤ j := le_trans (by exact_mod_cast h1X) hXj
  have hsub1 : cube z (l - 1) ⊆ cube z l := fun y hy ↦ by
    rw [mem_cube_iff_norm_sub_lt] at hy ⊢
    exact hy.trans_le (by gcongr <;> norm_num)
  have hsubx : cube x (l - j) ⊆ cube z l := fun y hy ↦ by
    rw [mem_cube_iff_norm_sub_lt] at hy hx ⊢
    have hle : (3 : ℝ) ^ (l - j) ≤ (3 : ℝ) ^ (l - 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (3 : ℝ) ^ l = 3 * (3 : ℝ) ^ (l - 1) := by
      rw [zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
      ring
    have htri := norm_sub_le_norm_sub_add_norm_sub y x z
    have h0 : (0 : ℝ) < (3 : ℝ) ^ (l - 1) := zpow_pos (by norm_num) _
    linarith only [htri, hy, hx, hle, h3, h0]
  have hQ : cube z l = openCube z ((3 : ℝ) ^ l) := ivcell_cube_eq_openCube z l
  -- the solution as an `H¹` function
  let ha : IsUniformlyElliptic (cube z l) a :=
    coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain z l).2.1
  have hDom : IsOpenBoundedConvexDomain (cube z l) := by
    rw [← compare_rotCube_one z l]
    exact isOpenBoundedConvexDomain_rotCube (one_mem _) z l
  obtain ⟨u, ⟨ψ, hψ⟩, -, hgrad, hsol⟩ := Weighted.exists_h1_of_isWeakSolution hDom
    ((eq_solution_iff _ (cube_isDomain z l) a ha ξ 0 _).1 rfl)
  have hsol0 : IsDivFormWeakSolutionOn a (cube z l) u 0 := fun φ ↦
    (hsol φ).trans (congrArg Neg.neg (integral_congr_ae (by
      filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube z l))] with y hy
      rw [hy])))
  -- the energy on the whole cube
  have hσ : 0 < sigmaBar M l := (Annealed.sigmaBar _ _).2
  have hglobal : Real.sqrt M.nu * normalizedL2On (openCube z ((3 : ℝ) ^ l))
      (fun y ↦ Real.sqrt (vecNormSq (u.grad y))) ≤
        R * (Real.sqrt (sigmaBar M l) * vecNorm ξ) := by
    have hcompare (v : H1Function (rotCube (1 : Mat d) z l))
        (hv : IsDivFormWeakSolutionOn a (rotCube 1 z l) v 0)
        (hb : ∃ w : H10Function (rotCube (1 : Mat d) z l),
          w.toH1Function.toFun =ᵐ[volume.restrict (rotCube (1 : Mat d) z l)]
            fun y ↦ v.toFun y - vecDot ξ y) :=
      compare_energy_affine_le (one_mem _) ((compare_rotCube_one z l).symm ▸ ha) hσ ξ v hv hb
        (t := 1 / 16) (by norm_num)
    rw [compare_rotCube_one] at hcompare
    have h := hcompare u hsol0 ⟨ψ, .of_forall fun y ↦ by simp [hψ]⟩
    rw [compare_sqrt_energy M.nu_pos.le
      (.of_forall (FirstOrder.osa_symmPart_coeffField M.nu l ω))] at h
    simpa only [normalizedL2On, Real.sq_sqrt (vecNormSq_nonneg _), ← hQ] using h
  -- SS (2.5) at the cutoff `l`, zero right side
  obtain ⟨w, hwg, hsolw⟩ : ∃ w : H1Function (openCube z ((3 : ℝ) ^ l)),
      w.grad = u.grad ∧ IsDivFormWeakSolutionOn a (openCube z ((3 : ℝ) ^ l)) w 0 := by
    rw [← hQ]
    exact ⟨u, rfl, hsol0⟩
  have hw : IsDivFormWeakSolutionOn (fun y ↦ M.nu • (1 : Mat d) + (1 : ℝ) •
      (Cutoff.cutoff l (Gauge.cutoffSampleOfOmegaReg hγpos ⟨ω, hj⟩)).toFun y)
      (openCube z ((3 : ℝ) ^ l)) w 0 := by
    have he : a.toFun = fun y ↦ M.nu • (1 : Mat d) + (1 : ℝ) •
        (Cutoff.cutoff l (Gauge.cutoffSampleOfOmegaReg hγpos ⟨ω, hj⟩)).toFun y := by
      refine funext fun y ↦ ?_
      rw [one_smul]
      exact (ivbridge_coeffField_split M.nu l ω y).trans
        (congrArg _ (ivbridge_cutoff_eq M hγpos hj l y))
    rwa [he] at hsolw
  have hzero :
      Holdercut.holdercutDataSeminorm (openCube z ((3 : ℝ) ^ l)) (0 : Vec d → Vec d) = 0 := by
    simp [Holdercut.holdercutDataSeminorm]
  have hxQ : x ∈ openCube z ((3 : ℝ) ^ (l - 1)) ∩ openCube z ((3 : ℝ) ^ l) :=
    ⟨ivcell_cube_eq_openCube z (l - 1) ▸ hx, hQ ▸ hsub1 hx⟩
  have hloc := (H true (some l) (by simp) 0 (hzero ▸ ENNReal.zero_lt_top) w hw _ (Or.inl rfl)).2
    x hxQ (l - j) (show l - j ≤ l - (X ω : ℤ) by omega)
  have hW : SpontaneousStochasticity.Classical.truncatedOpenCube z x ((3 : ℝ) ^ l)
      ((3 : ℝ) ^ (l - j)) = cube x (l - j) := by
    rw [SpontaneousStochasticity.Classical.truncatedOpenCube, ← ivcell_cube_eq_openCube, ← hQ,
      Set.inter_eq_left.2 hsubx]
  have hexp : (1 - α) * ((l : ℝ) - ((l - j : ℤ) : ℝ)) = (1 - α) * (j : ℝ) := by
    push_cast
    ring
  dsimp only at hloc
  rw [hW, hzero, hexp, hwg, ENNReal.toReal_zero, mul_zero, add_zero] at hloc
  have hbound := hloc.trans (mul_le_mul_of_nonneg_left hglobal
    (mul_nonneg (zero_le_one.trans hCreg) (Real.rpow_nonneg (by norm_num) _)))
  -- back to the integral of the gradient of `F`
  have hgradW : u.grad =ᵐ[volume.restrict (cube x (l - j))] grad :=
    ae_restrict_of_ae_restrict_of_subset hsubx hgrad
  have he : (fun y ↦ M.nu * vecNormSq (u.grad y)) =ᵐ[volume.restrict (cube x (l - j))]
      fun y ↦ M.nu * vecNormSq (grad y) :=
    hgradW.mono fun _ hy ↦ congrArg (fun q ↦ M.nu * vecNormSq q) hy
  have hi : IntegrableOn (fun y ↦ M.nu * vecNormSq (u.grad y)) (cube z l) := by
    refine Integrable.const_mul ?_ M.nu
    unfold vecNormSq vecDot
    exact integrable_finsetSum _ fun i _ ↦ (u.grad_memL2 i).integrable_mul (u.grad_memL2 i)
  refine ⟨(hi.mono_set hsubx).congr he, ?_⟩
  have hvol : (volume (cube x (l - j))).toReal = ((3 : ℝ) ^ (l - j)) ^ d :=
    TwoLevel.chain_volume_cube x (l - j)
  have hint : ∫ y in cube x (l - j), M.nu * vecNormSq (u.grad y) =
      ((3 : ℝ) ^ (l - j)) ^ d *
        (M.nu * volumeAverage (cube x (l - j)) fun y ↦ vecNormSq (u.grad y)) := by
    rw [integral_const_mul, volumeAverage, hvol]
    have h0 : ((3 : ℝ) ^ (l - j)) ^ d ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ (by norm_num))
    field_simp
  rw [← integral_congr_ae he, hint, ← vecNorm_sq_eq_vecNormSq]
  refine qienergy_scale M.nu_pos.le hσ.le (normalizedL2On_nonneg _ _) hbound ?_
  simp only [normalizedL2On_sq, Real.sq_sqrt (vecNormSq_nonneg _)]

end QuenchedIntermittency
