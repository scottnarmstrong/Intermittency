module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Compare.FaceGeometry
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Response
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.LagrangianP2
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.MeanField
import QuenchedIntermittency.Separation.CameronMartin.Shells
import QuenchedIntermittency.Separation.Growth.Errors.InnerFit
import QuenchedIntermittency.Separation.Growth.Errors.Poisson

/-! # The response of a cube to the mean fields of a block

Section 11, Step 6e, part (i) of the linear responses (`12-order.tex:337–340`): the Dirichlet solution on
`□_l` with the forcing `∇·(∑_k F_k ξ)`, where `F_k` is the mean of the active shell `k` under the tilted law,
has small oscillation on `□_l`, and on the inner cube `□_v` it is close to the linear function of slope
`η̄ 𝐃^{(K)} ξ`, with `η̄ = ∑_k 3^{γk}/σ`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open QuenchedIntermittency.OrderTilt QuenchedIntermittency.OrderTiltEvent
open QuenchedIntermittency.Separation

namespace QuenchedIntermittency.OrderLowerBlock

variable {d : ℕ}

private theorem memLp_affine_cube (l : ℤ) (c : ℝ) (ξ : Vec d) :
    MemLp (affineEval c ξ) 2 (volume.restrict (cube (0 : Vec d) l)) :=
  memScalarL2_of_continuous_of_isBoundedDomain (cube_isDomain (0 : Vec d) l).1.measurableSet
    (compare_cube_domain (0 : Vec d) l).1.isSobolevRegularDomain.2
    (by unfold affineEval vecDot; fun_prop)

private theorem memVectorL2_shell (l : ℤ) (j : ShellField d) (ξ : Vec d) :
    MemVectorL2 (cube (0 : Vec d) l) fun y ↦ matVecMul (j y) ξ := by
  refine MemLp.of_eval fun i ↦ memScalarL2_of_continuous_of_isBoundedDomain
    (cube_isDomain (0 : Vec d) l).1.measurableSet
    (compare_cube_domain (0 : Vec d) l).1.isSobolevRegularDomain.2 ?_
  change Continuous fun y ↦ ∑ a, j y i a * ξ a
  exact continuous_finsetSum _ fun a _ ↦
    ((Matrix.entryLinearMap ℝ ℝ i a).toContinuousLinearMap.continuous.comp
      j.1.1.continuous).mul continuous_const

private theorem affineEval_add (c c' : ℝ) (ξ ξ' y : Vec d) :
    affineEval (c + c') (ξ + ξ') y = affineEval c ξ y + affineEval c' ξ' y := by
  simp only [affineEval, vecDot_add_left]
  ring

/-- Dividing a Poisson equation by its coefficient. -/
theorem poisson_unit {U : Set (Vec d)} {σ : ℝ} (hσ : 0 < σ) {u : H1Function U}
    {f : Vec d → Vec d} (hu : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) U u f) :
    IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U u fun y ↦ σ⁻¹ • f y := by
  intro φ
  have h := hu φ
  rw [laplacian_pairing] at h
  have h1 := laplacian_pairing (1 : ℝ) u φ
  rw [one_smul, one_mul] at h1
  rw [h1]
  simp only [vecDot_smul_left, integral_const_mul]
  rw [← mul_neg, ← h, inv_mul_cancel_left₀ hσ.ne']

/-- A finite superposition of Poisson solutions: the distances to constants on `□_l` and to affine
functions on `□_v` add up. -/
private theorem exists_poisson_sum {l v : ℤ} (hv : v ≤ l) (σ : ℝ) (ξ : Vec d)
    (G : ℤ → ShellField d) (A B : ℤ → ℝ) (b : ℤ → Vec d) (s : Finset ℤ)
    (h : ∀ k ∈ s, ∃ ψ : H10Function (cube (0 : Vec d) l),
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube (0 : Vec d) l) ψ.toH1Function
        (fun y ↦ matVecMul (G k y) ξ) ∧
      (∃ c, (3 : ℝ) ^ (-l) * normalizedL2On (cube 0 l) (fun y ↦ ψ.toH1Function.toFun y - c) ≤ A k) ∧
      ∃ c ζ, vecNorm (ζ - b k) + (3 : ℝ) ^ (-v) *
        normalizedL2On (cube 0 v) (fun y ↦ ψ.toH1Function.toFun y - affineEval c ζ y) ≤ B k) :
    ∃ ψ : H10Function (cube (0 : Vec d) l),
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube (0 : Vec d) l) ψ.toH1Function
        (fun y ↦ matVecMul (∑ k ∈ s, G k y) ξ) ∧
      (∃ c, (3 : ℝ) ^ (-l) * normalizedL2On (cube 0 l) (fun y ↦ ψ.toH1Function.toFun y - c) ≤
        ∑ k ∈ s, A k) ∧
      ∃ c ζ, vecNorm (ζ - ∑ k ∈ s, b k) + (3 : ℝ) ^ (-v) *
        normalizedL2On (cube 0 v) (fun y ↦ ψ.toH1Function.toFun y - affineEval c ζ y) ≤
          ∑ k ∈ s, B k := by
  classical
  have hsub : cube (0 : Vec d) v ⊆ cube 0 l := compare_cube_mono 0 hv
  induction s using Finset.induction_on with
  | empty =>
    have hz : (0 : H10Function (cube (0 : Vec d) l)).toH1Function.toFun = 0 := rfl
    have hn (W : Set (Vec d)) : normalizedL2On W (fun _ ↦ (0 : ℝ)) = 0 := by
      simp [normalizedL2On, volumeAverage]
    refine ⟨0, ?_, ⟨0, ?_⟩, 0, 0, ?_⟩
    · intro φ
      have hg : (0 : H10Function (cube (0 : Vec d) l)).toH1Function.grad = 0 := rfl
      simp [hg, vecDot, matVecMul]
    · simp [hz, hn]
    · simp [hz, hn, affineEval, vecDot, vecNorm]
  | insert k s hk ih =>
    obtain ⟨ψ, hψ, ⟨c, hc⟩, c₁, ζ, hζ⟩ := ih fun k' hk' ↦ h k' (Finset.mem_insert_of_mem hk')
    obtain ⟨ψ', hψ', ⟨c', hc'⟩, c₁', ζ', hζ'⟩ := h k (Finset.mem_insert_self k s)
    have hm := ψ.toH1Function.memL2
    have hm' := ψ'.toH1Function.memL2
    have hadd (y : Vec d) : (ψ' + ψ).toH1Function.toFun y =
        ψ'.toH1Function.toFun y + ψ.toH1Function.toFun y := rfl
    have hL2 : MemVectorL2 (cube (0 : Vec d) l) fun y ↦ matVecMul (∑ k ∈ s, G k y) ξ := by
      have he : (fun y ↦ matVecMul (∑ k ∈ s, G k y) ξ) =
          fun y ↦ ∑ k ∈ s, matVecMul (G k y) ξ := funext fun y ↦ Matrix.sum_mulVec _ _ _
      rw [he]
      exact memLp_finsetSum _ fun k _ ↦ memVectorL2_shell l (G k) ξ
    refine ⟨ψ' + ψ, ?_, ⟨c' + c, ?_⟩, c₁' + c₁, ζ' + ζ, ?_⟩
    · have h1 := laplacian_add (memVectorL2_shell l (G k) ξ) hL2 hψ' hψ
      have he : (fun y ↦ matVecMul (∑ k ∈ insert k s, G k y) ξ) =
          (fun y ↦ matVecMul (G k y) ξ) + fun y ↦ matVecMul (∑ k ∈ s, G k y) ξ := by
        funext y
        rw [Finset.sum_insert hk]
        exact Matrix.add_mulVec _ _ _
      rw [he]
      exact h1
    · rw [Finset.sum_insert hk]
      have hf : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) l)) :=
        isFiniteMeasure_restrict.2 (compare_cube_domain (0 : Vec d) l).2.2.1
      have h1 : normalizedL2On (cube 0 l) (fun y ↦
          ψ'.toH1Function.toFun y - c' + (ψ.toH1Function.toFun y - c)) ≤
          normalizedL2On (cube 0 l) (fun y ↦ ψ'.toH1Function.toFun y - c') +
            normalizedL2On (cube 0 l) (fun y ↦ ψ.toH1Function.toFun y - c) :=
        normalizedL2On_add_le (hm'.sub (memLp_const c')) (hm.sub (memLp_const c))
      have h2 := mul_le_mul_of_nonneg_left h1 (zpow_nonneg three_pos.le (-l))
      have he : (fun y ↦ (ψ' + ψ).toH1Function.toFun y - (c' + c)) = fun y ↦
          ψ'.toH1Function.toFun y - c' + (ψ.toH1Function.toFun y - c) := by
        funext y; rw [hadd]; ring
      rw [he]
      linarith only [h2, hc, hc']
    · rw [Finset.sum_insert hk, Finset.sum_insert hk]
      have hr {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) l))) :
          MemLp f 2 (volume.restrict (cube (0 : Vec d) v)) :=
        hf.mono_measure (Measure.restrict_mono hsub le_rfl)
      have h1 : normalizedL2On (cube 0 v) (fun y ↦
          ψ'.toH1Function.toFun y - affineEval c₁' ζ' y +
            (ψ.toH1Function.toFun y - affineEval c₁ ζ y)) ≤
          normalizedL2On (cube 0 v) (fun y ↦ ψ'.toH1Function.toFun y - affineEval c₁' ζ' y) +
            normalizedL2On (cube 0 v) (fun y ↦ ψ.toH1Function.toFun y - affineEval c₁ ζ y) :=
        normalizedL2On_add_le ((hr hm').sub (memLp_affine_cube v c₁' ζ'))
          ((hr hm).sub (memLp_affine_cube v c₁ ζ))
      have h2 := mul_le_mul_of_nonneg_left h1 (zpow_nonneg three_pos.le (-v))
      have he : (fun y ↦ (ψ' + ψ).toH1Function.toFun y - affineEval (c₁' + c₁) (ζ' + ζ) y) = fun y ↦
          ψ'.toH1Function.toFun y - affineEval c₁' ζ' y +
            (ψ.toH1Function.toFun y - affineEval c₁ ζ y) := by
        funext y; rw [hadd, affineEval_add]; ring
      have h3 := chain_vecNorm_add_le (ζ' - b k) (ζ - ∑ k ∈ s, b k)
      rw [show ζ' - b k + (ζ - ∑ k ∈ s, b k) = ζ' + ζ - (b k + ∑ k ∈ s, b k) by abel] at h3
      rw [he]
      linarith only [h2, h3, hζ, hζ']

/-- The solution for one shell, in the form of the distances, from the solution at the unit scale. -/
private theorem poisson_shell [NeZero d] (L J k : ℤ) (hJL : -J ≤ L) (γ σ : ℝ) (hσ : 0 < σ)
    (f : ShellField d) (ξ b : Vec d) (I : Finset ℤ) (hk : k ∈ I) (w : H10Function (cube (0 : Vec d) L))
    (hw : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) L)
      w.toH1Function (fun x ↦ matVecMul (f x) ξ)) {A B : ℝ}
    (hA : cubeOscillation (cube (0 : Vec d) L) L w.toH1Function.toFun ≤ A)
    (hB : let u := w.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J)).1 (compare_cube_mono 0 hJL)
      vecNorm (affineSlope (cube (0 : Vec d) (-J)) (cube_isDomain (0 : Vec d) (-J))
        (u.memL2.toLp u.toFun) - b) + affineExcessScaled (-J) (cube (0 : Vec d) (-J)) u.toFun ≤ B) :
    ∃ ψ : H10Function (cube (0 : Vec d) (L + k)),
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube (0 : Vec d) (L + k)) ψ.toH1Function
        (fun y ↦ matVecMul (qicm_shellShift γ f 1 I k y) ξ) ∧
      (∃ c, (3 : ℝ) ^ (-(L + k)) * normalizedL2On (cube 0 (L + k))
        (fun y ↦ ψ.toH1Function.toFun y - c) ≤ (3 : ℝ) ^ (γ * (k : ℝ)) / σ * A) ∧
      ∃ c ζ, vecNorm (ζ - ((3 : ℝ) ^ (γ * (k : ℝ)) / σ) • b) + (3 : ℝ) ^ (-(-J + k)) *
        normalizedL2On (cube 0 (-J + k)) (fun y ↦ ψ.toH1Function.toFun y - affineEval c ζ y) ≤
          (3 : ℝ) ^ (γ * (k : ℝ)) / σ * B := by
  obtain ⟨ψ, h₁, h₂, h₃, h₄⟩ := qigrowA_scaled_poisson L J k hJL γ 1 σ one_pos hσ f ξ I hk w hw
  rw [one_mul] at h₂ h₃ h₄
  set η : ℝ := (3 : ℝ) ^ (γ * (k : ℝ)) / σ with hη
  have hη0 : 0 ≤ η := by positivity
  refine ⟨ψ, h₁, ⟨volumeAverage (cube 0 (L + k)) ψ.toH1Function.toFun, ?_⟩, ?_⟩
  · exact (le_of_eq h₂).trans (mul_le_mul_of_nonneg_left hA hη0)
  · let ψ₀ := ψ.toH1Function.restrict (cube_isDomain (0 : Vec d) (-J + k)).1
      (compare_cube_mono 0 (add_le_add_left hJL k))
    obtain ⟨c, hc⟩ := affineMinimizer_toLp (cube_isDomain (0 : Vec d) (-J + k)) ψ₀.memL2
    refine ⟨c, affineSlope (cube (0 : Vec d) (-J + k)) (cube_isDomain (0 : Vec d) (-J + k))
      (ψ₀.memL2.toLp ψ₀.toFun), ?_⟩
    refine le_trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
      ((mul_add η _ _).symm.le.trans (mul_le_mul_of_nonneg_left hB hη0))
    · rw [h₃, ← smul_sub, chain_vecNorm_smul, abs_of_nonneg hη0]
    · rw [← h₄]
      exact congrArg _ hc

/-- `(1 + x) 3^{-x}` is nonincreasing on the nonnegative integers. -/
private theorem one_add_mul_zpow_anti {J J' : ℤ} (hJ : 0 ≤ J) (h : J ≤ J') :
    (1 + (J' : ℝ)) * (3 : ℝ) ^ (-J') ≤ (1 + (J : ℝ)) * (3 : ℝ) ^ (-J) := by
  induction J', h using Int.leInduction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    have h0 : (0 : ℝ) ≤ n := by exact_mod_cast hJ.trans hn
    have h1 : (3 : ℝ) ^ (-(n + 1)) = (3 : ℝ) ^ (-n) / 3 := by
      rw [neg_add, zpow_add₀ three_ne_zero, zpow_neg_one, div_eq_mul_inv]
    have h2 : (0 : ℝ) < (3 : ℝ) ^ (-n) := zpow_pos three_pos _
    rw [h1]
    push_cast
    have h3 := mul_nonneg h0 h2.le
    linarith only [h2, h3]

variable [NeZero d]

/-- **The response to the mean fields of a block.** Let `mean` be the mean of the shells under
the law tilted on the shells `I`, and let `[p, q] ⊆ I`. If `q + r + 3 ≤ l` and `v + J ≤ p`, then the
Dirichlet solution on `□_l` with the forcing `σ⁻¹ ∇·(∑_{p ≤ k ≤ q} mean_k ξ)` has oscillation at most
`C K η̄ 3^{-d(l-q-r-2)/2} |ξ|` on `□_l`, and on `□_v` its slope is `η̄ 𝐃^{(K)} ξ` and its excess is zero,
up to `C (1 + K) η̄ (3^{-dr/2} + (1 + J) 3^{-J}) |ξ|`. -/
theorem exists_meanResponse (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ (rstar : ℕ) (C : ℝ), Real.sqrt d ≤ 3 ^ rstar ∧ 0 < C ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ r : ℕ, rstar ≤ r → ∀ (I : Finset ℤ) (K : ℝ), 0 ≤ K → ∀ mean : ℤ → ShellField d,
      (∀ k x i j, mean k x i j = ∫ ω, ω k x i j ∂shellTilt M cstar r 0 I K) →
      ∀ p q l v J : ℤ, Finset.Icc p q ⊆ I → q + r + 3 ≤ l → 0 ≤ J → v + J ≤ p → ∀ hv : v ≤ l,
      ∀ σ : ℝ, 0 < σ → ∀ ξ : Vec d,
      let η := ∑ k ∈ Finset.Icc p q, (3 : ℝ) ^ (γ * (k : ℝ)) / σ
      let D := tiltedStrainMatrix d cstar
        (deriv (cgf (truncatedStrain (d := d) cstar r) (ShellField.zeroShellLaw M.P).toMeasure) K)
      ∃ ψ : H10Function (cube (0 : Vec d) l),
        IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) l) ψ.toH1Function
          (fun y ↦ σ⁻¹ • matVecMul (∑ k ∈ Finset.Icc p q, mean k y) ξ) ∧
        cubeOscillation (cube (0 : Vec d) l) l ψ.toH1Function.toFun ≤
          η * (C * K * (3 : ℝ) ^ (-((d : ℝ) * ((l : ℝ) - q - r - 2) / 2)) * vecNorm ξ) ∧
        let u := ψ.toH1Function.restrict (cube_isDomain (0 : Vec d) v).1 (compare_cube_mono 0 hv)
        vecNorm (affineSlope (cube (0 : Vec d) v) (cube_isDomain (0 : Vec d) v)
            (u.memL2.toLp u.toFun) - η • matVecMul D ξ) +
          affineExcessScaled v (cube (0 : Vec d) v) u.toFun ≤
          η * (C * (1 + K) * ((3 : ℝ) ^ (-((d : ℝ) * r / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) *
            vecNorm ξ) := by
  obtain ⟨rstar, C, hrs, hC, hresp⟩ := exists_tiltedField_response d cstar hcstar.1
  refine ⟨rstar, 15 * C, hrs, by positivity, ?_⟩
  intro γ M hM hR r hr I K hK mean hmean p q l v J hpq hql hJ hvJ hv σ hσ ξ η D
  have hr' : Real.sqrt d ≤ 3 ^ r := hrs.trans (pow_le_pow_right₀ (by norm_num) hr)
  have hρ : IsModelZeroShellLaw cstar (ShellField.zeroShellLaw M.P) :=
    ⟨hcstar, M, hM.1.symm ▸ hM, hR, rfl⟩
  obtain ⟨f, hf, -, -, hw⟩ := hresp _ hρ r hr K hK
  obtain ⟨f', hf', m', hm', -, hm''⟩ := exists_shellTilt_mean cstar hcstar M hM hR r hr' 0 I hK
  have hff (x : Vec d) : f' x = f x := by
    ext i j
    rw [hf' x i j, (hf x i j).2]
  -- the mean of an active shell
  have hmk (k : ℤ) (hk : k ∈ Finset.Icc p q) (y : Vec d) :
      mean k y = qicm_shellShift γ f 1 I k y := by
    have hkI := hpq hk
    rw [qicm_shellShift_apply, ite_eq_left hkI, one_smul]
    have h1 : mean k y = m' k y := by
      ext i j
      rw [hmean k y i j, (hm'' k y i j).2]
    rw [h1, hm' k hkI, scaledField_apply, sub_zero, hff]
  set n₀ := vecNorm ξ with hn₀
  have hn : 0 ≤ n₀ := vecNorm_nonneg ξ
  let A₀ := C * K * (3 : ℝ) ^ (-((d : ℝ) * ((l : ℝ) - q - r - 2) / 2)) * n₀
  let B₀ := C * (1 + K) * ((3 : ℝ) ^ (-((d : ℝ) * r / 2)) + (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) * n₀
  have hη (k : ℤ) : 0 ≤ (3 : ℝ) ^ (γ * (k : ℝ)) / σ := by positivity
  have hone := exists_poisson_sum hv σ ξ mean (fun k ↦ (3 : ℝ) ^ (γ * (k : ℝ)) / σ * A₀)
    (fun k ↦ (3 : ℝ) ^ (γ * (k : ℝ)) / σ * B₀)
    (fun k ↦ ((3 : ℝ) ^ (γ * (k : ℝ)) / σ) • matVecMul D ξ) (Finset.Icc p q) fun k hk ↦ by
      have hk' := Finset.mem_Icc.1 hk
      obtain ⟨w, hw₁, hw₂, hw₃⟩ := hw (l - k) (by omega) ξ
      have hA : cubeOscillation (cube (0 : Vec d) (l - k)) (l - k) w.toH1Function.toFun ≤ A₀ := by
        refine hw₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)) hn)
        have h1 : (k : ℝ) ≤ q := by exact_mod_cast hk'.2
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d)
        push_cast
        linarith only [h2]
      have hB := (hw₃ (k - v) (by omega)).trans (show _ ≤ B₀ from
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right
          (one_add_mul_zpow_anti hJ (show J ≤ k - v by omega)) _) (by positivity)) hn)
      have h := poisson_shell (l - k) (k - v) k (by omega) γ σ hσ f ξ (matVecMul D ξ) I (hpq hk) w hw₁
        hA hB
      rw [sub_add_cancel, show -(k - v) + k = v by ring] at h
      simpa only [hmk k hk] using h
  obtain ⟨ψ, h₁, ⟨c, h₂⟩, c', ζ, h₃⟩ := hone
  rw [← Finset.sum_mul] at h₂ h₃
  rw [← Finset.sum_smul] at h₃
  have hm := ψ.toH1Function.memL2
  refine ⟨ψ, poisson_unit hσ h₁, ?_, ?_⟩
  · have hf : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) l)) :=
      isFiniteMeasure_restrict.2 (compare_cube_domain (0 : Vec d) l).2.2.1
    have h := normalizedL2On_sub_average_le_sub_const
      ((cube_isDomain (0 : Vec d) l).1.measure_pos volume (cube_isDomain (0 : Vec d) l).2.2)
      (compare_cube_domain (0 : Vec d) l).2.2.1 (hm.integrable one_le_two) hm.integrable_sq c
    have hη0 : 0 ≤ η := Finset.sum_nonneg fun k _ ↦ hη k
    have hA0 : 0 ≤ A₀ := by positivity
    refine (mul_le_mul_of_nonneg_left h (zpow_nonneg three_pos.le _)).trans (h₂.trans ?_)
    have := mul_nonneg hη0 hA0
    have e : η * (15 * C * K * (3 : ℝ) ^ (-((d : ℝ) * ((l : ℝ) - q - r - 2) / 2)) * n₀) =
        15 * (η * A₀) := by dsimp only [A₀]; ring
    rw [e]
    linarith only [this]
  · intro u
    have hdom := (compare_cube_domain (0 : Vec d) v).1
    have hfv : IsFiniteMeasure (volumeMeasureOn (cube (0 : Vec d) v)) :=
      isFiniteMeasure_restrict.2 (compare_cube_domain (0 : Vec d) v).2.2.1
    let ℓ := (H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ζ).addConst c'
    have hℓ : ℓ.toFun = affineEval c' ζ := by
      funext y
      change (H1Function.affineOnIsSobolevRegularDomain _ ζ).toFun y + c' = _
      rw [H1Function.affineOnIsSobolevRegularDomain_apply, affineEval, add_comm]
      rfl
    have hfit := qigrowA_inner_fit v u ℓ 0 0 c' ζ 0 hℓ
    have hz : (0 : H1Function (cube (0 : Vec d) v)).memL2.toLp
        (0 : H1Function (cube (0 : Vec d) v)).toFun = 0 := MemLp.toLp_zero _
    have hs0 : affineSlope (cube (0 : Vec d) v) (cube_isDomain 0 v) 0 = 0 :=
      (FirstOrder.osa_isLinearMap_affineSlope (cube_isDomain (0 : Vec d) v)).map_zero
    have hE0 : affineExcessScaled v (cube (0 : Vec d) v)
        (0 : H1Function (cube (0 : Vec d) v)).toFun = 0 := by
      have h1 : affineExcessRaw (cube (0 : Vec d) v)
          (0 : H1Function (cube (0 : Vec d) v)).toFun = 0 := by
        refine le_antisymm ((affineExcessRaw_le_affineDistOn _ _ 0 0).trans_eq ?_)
          (affineExcessRaw_nonneg ..)
        simp [affineDistOn, affineEval, vecDot, normalizedL2On, volumeAverage]
      rw [affineExcessScaled, h1, mul_zero]
    have hR : (u - ℓ - 0 - 0 : H1Function (cube (0 : Vec d) v)).toFun =
        fun y ↦ ψ.toH1Function.toFun y - affineEval c' ζ y := by
      simp only [H1Function.sub_toFun, sub_zero, hℓ]
      rfl
    dsimp only at hfit
    rw [hz, hs0, hE0, hR, add_zero, add_zero, sub_zero, show vecNorm (0 : Vec d) = 0 by
      simp [vecNorm], add_zero, zero_add] at hfit
    have h1 := chain_vecNorm_add_le (affineSlope (cube (0 : Vec d) v) (cube_isDomain (0 : Vec d) v)
      (u.memL2.toLp u.toFun) - ζ) (ζ - η • matVecMul D ξ)
    rw [sub_add_sub_cancel] at h1
    have h2 := vecNorm_nonneg (ζ - η • matVecMul D ξ)
    have e : η * (15 * C * (1 + K) * ((3 : ℝ) ^ (-((d : ℝ) * r / 2)) +
        (1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) * n₀) = 15 * (η * B₀) := by dsimp only [B₀]; ring
    rw [e]
    linarith only [hfit, h1, h2, h₃]

end QuenchedIntermittency.OrderLowerBlock
