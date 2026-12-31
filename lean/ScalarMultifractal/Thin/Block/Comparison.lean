module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.cubeError
public import ScalarMultifractal.Dimension.Local.Setting.Objects
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import IntermittentField.Frozen.localComparison_caccioppoli
import IntermittentField.Frozen.localComparison_energy_solution
import LagrangianIntermittency.Cubes.Local.Shift
import ScalarMultifractal.Dimension.Local.Dirichlet
import ScalarMultifractal.Dimension.Local.Oscillation
import ScalarMultifractal.Dimension.Local.Setting.Geometry
import ScalarMultifractal.Dimension.Local.Setting.GoodScale
import ScalarMultifractal.Dimension.Local.Solution

/-! # The comparison on a cell which passes the tests (Lemma 9.5)

Source: `sections/09-thin.tex:59-72`. For `I = x + □_l`, `W_I = x + □_{l+2}` and
`V_I = x + □_{l+2+b}` let `w` be a finite family of solutions on `V_I` with the affine minimizers
`c_a + ζ_a · y` on `W_I`, let `D_T = ∑_a ⨍_T ν|∇w_a|²` and `P_I = σ̄_{l+2} ∑_a |ζ_a|²`. If `I`
passes the tests `(b, t)` and `D_{V_I} ≤ K D_I`, then `c_P D_I ≤ P_I ≤ C K D_I`, the energy of the
remainder is at most `δ D_I`, and `D_{W_I} ≤ C K P_I`. The scalar case is the family with one
element and the vector case the family indexed by the coordinates. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ}

/-- `D_T(G) = ∑_a ⨍_T ν|G_a|²` for a finite family of fields. -/
@[expose] noncomputable def energyOn {ι : Type} [Fintype ι] (ν : ℝ) (T : Set (Vec d))
    (G : ι → Vec d → Vec d) : ℝ :=
  ∑ a, volumeAverage T fun y ↦ ν * vecNormSq (G a y)

/-- `|S|² = ∑_a |S_a|²` for a finite family of vectors. -/
@[expose] noncomputable def slopeSq {ι : Type} [Fintype ι] (S : ι → Vec d) : ℝ :=
  ∑ a, vecNormSq (S a)

/-- **The tests `(b, t)`** for the cell `I = x + □_l`: `V_I ⊆ D = □_0` and `l + 2 + b ≤ 0`,
`e(x + □_r; 0) ≤ t` for `l + 2 ≤ r ≤ l + 2 + b`, `e(W_I; l + 2) ≤ t`, and `Z⁺_I ≤ γ^{-1/8}`. -/
@[expose] def PassesTests (γ : ℝ) (M : ABKModel d) (b : ℕ) (t : ℝ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) : Prop :=
  cube x (l + 2 + b) ⊆ cube 0 0 ∧ l + 2 + b ≤ 0 ∧
    (∀ r ∈ Finset.Icc (l + 2) (l + 2 + b), cubeError M 0 x r (1 / 32) ω ≤ t) ∧
    cubeError M (l + 2) x (l + 2) (1 / 32) ω ≤ t ∧
    upperShellSize γ x l ω ≤ γ ^ (-(1 / 8) : ℝ)

/-- `c_P = (64 · 9^d)⁻¹`. -/
@[expose] noncomputable def cP (d : ℕ) : ℝ := (64 * 9 ^ d)⁻¹

theorem cP_pos (d : ℕ) : 0 < cP d := by unfold cP; positivity

theorem cP_le_one (d : ℕ) : cP d ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  linarith only [one_le_pow₀ (n := d) (by norm_num : (1 : ℝ) ≤ 9)]

theorem energyOn_nonneg {ι : Type} [Fintype ι] {ν : ℝ} (hν : 0 ≤ ν) (T : Set (Vec d))
    (G : ι → Vec d → Vec d) : 0 ≤ energyOn ν T G :=
  Finset.sum_nonneg fun a _ ↦ volumeAverage_energy_nonneg hν T (G a)

theorem slopeSq_nonneg {ι : Type} [Fintype ι] (S : ι → Vec d) : 0 ≤ slopeSq S :=
  Finset.sum_nonneg fun a _ ↦ vecNormSq_nonneg (S a)

/-- `⨍_T ν|G|² ≤ 2 ⨍_T ν|H|² + 2 ⨍_T ν|G - H|²`. -/
theorem average_energy_le_two_add {ν : ℝ} (hν : 0 ≤ ν) {T : Set (Vec d)} {G H : Vec d → Vec d}
    (hG : MemVectorL2 T G) (hH : MemVectorL2 T H) :
    volumeAverage T (fun y ↦ ν * vecNormSq (G y)) ≤
      2 * volumeAverage T (fun y ↦ ν * vecNormSq (H y)) +
        2 * volumeAverage T (fun y ↦ ν * vecNormSq (G y - H y)) := by
  have hi₁ : Integrable (fun y ↦ 2 * (ν * vecNormSq (H y))) (volume.restrict T) :=
    ((compare_integrable_vecNormSq hH).const_mul ν).const_mul 2
  have hi₂ : Integrable (fun y ↦ 2 * (ν * vecNormSq (G y - H y))) (volume.restrict T) :=
    ((compare_integrable_vecNormSq (hG.sub hH)).const_mul ν).const_mul 2
  simp only [volumeAverage]
  rw [mul_left_comm 2, mul_left_comm 2, ← mul_add, ← integral_const_mul 2, ← integral_const_mul 2,
    ← integral_add hi₁ hi₂]
  refine mul_le_mul_of_nonneg_left (integral_mono ((compare_integrable_vecNormSq hG).const_mul ν)
    (hi₁.add hi₂) fun y ↦ ?_) (inv_nonneg.2 ENNReal.toReal_nonneg)
  have h := vecNormSq_add_le (H y) (G y - H y)
  rw [add_sub_cancel] at h
  have := mul_le_mul_of_nonneg_left h hν
  linarith only [this]

/-- The energy of the affine solution on a good window: `⨍_W ν|∇F(W, ζ, 0; a_r)|² ≤ 9 σ̄_r |ζ|²`
if `e(W; r) ≤ 1`. -/
theorem average_affine_energy_le [NeZero d] (hd : 2 ≤ d) (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d)
    (r : ℤ) (he : cubeError M r x r (1 / 32) ω ≤ 1) (ζ : Vec d) :
    volumeAverage (cube x r) (fun y ↦ M.nu * vecNormSq (solutionGrad (cube x r) (cube_isDomain x r)
      (coeffField M.nu r ω) (coeffField_isUniformlyElliptic M.nu_pos r ω (cube_isDomain x r).2.1)
      ζ 0 y)) ≤ 9 * (sigmaBar M r * vecNormSq ζ) := by
  have hσ : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hshift : Root.rootCutoffShift M.nu 1 x r r ω = 0 := by
    ext i j
    simp [Root.rootCutoffShift, volumeAverageMat, volumeAverage]
  rw [cubeError, hshift] at he
  simp only [sub_zero] at he
  have h := localComparison_energy_solution d hd x r (coeffField M.nu r ω)
    (coeffField_isUniformlyElliptic M.nu_pos r ω (cube_isDomain x r).2.1) M.nu M.nu_pos
    (.of_forall fun p ↦ FirstOrder.osa_symmPart_coeffField M.nu r ω p) _ hσ ζ (1 / 32) (by norm_num)
  have h' := pow_le_pow_left₀ (by positivity) (h.trans (mul_le_mul_of_nonneg_right
    (show _ ≤ (3 : ℝ) by linarith only [he]) (vecNorm_nonneg ζ))) 2
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt M.nu_pos.le,
    Real.sq_sqrt (compare_average_nonneg fun _ ↦ vecNormSq_nonneg _), mul_pow,
    vecNorm_sq_eq_vecNormSq, inv_mul_le_iff₀ hσ] at h'
  simp only [volumeAverage] at h' ⊢
  rw [integral_const_mul, mul_left_comm]
  exact h'.trans_eq (by ring)

/-- The energy on `W = x + □_{l+2}` of a solution on `U = x + □_{l+4}` with `e(U; 0) ≤ 1`, by the
Caccioppoli inequality. -/
theorem exists_window_energy_le_oscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (k : ℤ),
      cubeError M 0 x k (1 / 32) ω ≤ 1 →
      ∀ u : H1Function (cube x k), IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube x k) u 0 →
        volumeAverage (cube x (k - 2)) (fun y ↦ M.nu * vecNormSq (u.grad y)) ≤
          C * (sigmaBar M k * cubeOscillation (cube x k) k u.toFun ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := localComparison_caccioppoli d hd
  refine ⟨16 * C₀ ^ 2 + 1, by positivity, fun M ω x k he u hu ↦ ?_⟩
  obtain ⟨hb, hsym, hw⟩ := LagrangianIntermittency.licube_shift_solution M 0 x k ω u hu
  have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
  have hc := hC₀ x k _ hb M.nu M.nu_pos hsym _ hσ u hw
  change _ ≤ C₀ * (1 + cubeError M 0 x k (1 / 8) ω) ^ 2 * _ at hc
  have he0 : 0 ≤ cubeError M 0 x k (1 / 8) ω := homogErrorS_nonneg (by norm_num) _ _ _ _ _
  have he1 : cubeError M 0 x k (1 / 8) ω ≤ 1 :=
    (homogErrorS_antitone (by norm_num) (by norm_num) 1 x k _ _).trans he
  set A := volumeAverage (cube x (k - 2)) fun y ↦ vecNormSq (u.grad y) with hAdef
  set N := cubeOscillation (cube x k) k u.toFun
  have hA : 0 ≤ A := compare_average_nonneg fun _ ↦ vecNormSq_nonneg _
  have h2 := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt M.nu_pos.le, Real.sq_sqrt hA,
    mul_pow, mul_pow] at h2
  have h3 : ((1 + cubeError M 0 x k (1 / 8) ω) ^ 2) ^ 2 ≤ 16 := by
    refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
      (by linarith only [he1] : _ ≤ (2 : ℝ)) 2) 2).trans_eq (by norm_num)
  have h4 : (sigmaBar M k)⁻¹ * (M.nu * A) ≤ (16 * C₀ ^ 2 + 1) * N ^ 2 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg C₀)) (sq_nonneg N)
    linarith only [h2, this, sq_nonneg N]
  have h5 := mul_le_mul_of_nonneg_left h4 hσ.le
  rw [mul_inv_cancel_left₀ hσ.ne'] at h5
  have h6 : volumeAverage (cube x (k - 2)) (fun y ↦ M.nu * vecNormSq (u.grad y)) = M.nu * A := by
    simp only [hAdef, volumeAverage, integral_const_mul]
    ring
  rw [h6]
  linarith only [h5]

/-- The bound of the remainder: `s = 3^{-b/2}`, `g = γ (Z⁺)²`, and the energies on `V` and `W`. -/
private theorem remainder_le {C C₁ K s t g ρ EV EW EI R δ : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
    (hEV : 0 ≤ EV) (hEI : 0 ≤ EI) (ht0 : 0 ≤ t) (hs : s ≤ ρ) (ht : t ≤ ρ) (hg0 : 0 ≤ g) (hg : g ≤ ρ)
    (hρ1 : ρ ≤ 1) (hR : R ≤ C * (s + t ^ 2) * EV + C * g * EW) (hW : EW ≤ C₁ * EV)
    (hbal : EV ≤ K * EI) (hρ : C * (2 + C₁) * K * ρ ≤ δ) : R ≤ δ * EI := by
  have hρ0 : 0 ≤ ρ := ht0.trans ht
  have h₀ : t ^ 2 ≤ ρ := by
    calc t ^ 2 = t * t := sq t
      _ ≤ ρ * 1 := mul_le_mul ht (ht.trans hρ1) ht0 hρ0
      _ = ρ := mul_one ρ
  have h₁ : C * (s + t ^ 2) * EV ≤ C * (2 * ρ) * EV :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hs, h₀]) hC) hEV
  have h₂ : C * g * EW ≤ C * ρ * (C₁ * EV) :=
    (mul_le_mul_of_nonneg_left hW (mul_nonneg hC hg0)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg hC) (mul_nonneg hC₁ hEV))
  have h₃ : C * (2 + C₁) * ρ * EV ≤ C * (2 + C₁) * ρ * (K * EI) :=
    mul_le_mul_of_nonneg_left hbal (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hρ hEI
  linarith only [hR, h₁, h₂, h₃, h₄]

/-- `γ (Z⁺)² ≤ γ^{1/2}` if `Z⁺ ≤ γ^{-1/8}`. -/
private theorem gamma_mul_sq_le {γ Z ρ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hρ : 0 ≤ ρ)
    (hγρ : γ ≤ ρ ^ 2) (hZ0 : 0 ≤ Z) (hZ : Z ≤ γ ^ (-(1 / 8) : ℝ)) : γ * Z ^ 2 ≤ ρ := by
  have h₁ : Z ^ 2 ≤ γ ^ (-(1 / 2) : ℝ) := by
    refine (pow_le_pow_left₀ hZ0 hZ 2).trans ?_
    rw [← Real.rpow_mul_natCast hγ.le]
    exact Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by norm_num)
  have h₂ : γ * γ ^ (-(1 / 2) : ℝ) = Real.sqrt γ := by
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 1 [← Real.rpow_one γ]
    rw [← Real.rpow_add hγ]
    norm_num
  exact (mul_le_mul_of_nonneg_left h₁ hγ.le).trans (h₂.trans_le (Real.sqrt_le_iff.2 ⟨hρ, hγρ⟩))

/-- **The bounds of Lemma 9.5 for one solution**: with `E_T = ⨍_T ν|∇w|²` and `P = σ̄_{l+2}|ζ|²`,
`P ≤ C E_V`, `E_W ≤ C E_V`, `E_I(F) ≤ 9^{d+1} P`, and the bound of the remainder. -/
private theorem exists_component_bounds (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C Cexc εs γ₀ : ℝ, 1 ≤ C ∧ 0 < Cexc ∧ εs ∈ Set.Ioc 0 1 ∧ γ₀ ∈ Set.Ioc 0 1 ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (t : ℝ), 2 ≤ b → t ∈ Set.Ioc 0 εs → Cexc * b * t ≤ 1 →
    ∀ (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d), PassesTests γ M b t x l ω →
    ∀ w : H1Function (cube x (l + 2 + b)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube x (l + 2 + b)) w 0 →
    ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (l + 2)) w.toFun c ζ →
    let GF := solutionGrad (cube x (l + 2)) (cube_isDomain x (l + 2)) (coeffField M.nu (l + 2) ω)
      (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) ζ 0
    let E := fun T : Set (Vec d) ↦ volumeAverage T fun y ↦ M.nu * vecNormSq (w.grad y)
    sigmaBar M (l + 2) * vecNormSq ζ ≤ C * E (cube x (l + 2 + b)) ∧
    E (cube x (l + 2)) ≤ C * E (cube x (l + 2 + b)) ∧
    E (cube x l) ≤ 2 * (9 ^ (d + 1) * (sigmaBar M (l + 2) * vecNormSq ζ)) +
      2 * volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (w.grad y - GF y)) ∧
    volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (w.grad y - GF y)) ≤
      C * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + t ^ 2) * E (cube x (l + 2 + b)) +
        C * (γ * upperShellSize γ x l ω ^ 2) * E (cube x (l + 2)) := by
  obtain ⟨_, εs, C', Cch, -, hεs, hC', hCch, H⟩ := exists_localComparison_solution d hd
  obtain ⟨C, γ₁, hC, hγ₁, H⟩ := H cstar hc
  obtain ⟨C₁, hC₁, H₁⟩ := exists_window_energy_le_oscillation d hd
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₂, hγ₂, hdiff⟩ := hdiff cstar hc.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hC3 : C ≤ C ^ 3 := le_self_pow₀ hC three_ne_zero
  refine ⟨C ^ 3 + C₁ * 18 * C ^ 3, 2 * C' * Cch, εs, min γ₁ γ₂, ?_, by positivity, hεs,
    ⟨lt_min hγ₁.1 hγ₂.1, (min_le_left _ _).trans (hγ₁.2.trans (by norm_num))⟩, ?_⟩
  · have : 0 ≤ C₁ * 18 * C ^ 3 := by positivity
    linarith only [this, hC, hC3]
  intro γ M hM hγ b t hb ht hbt x l ω hT w hw c ζ hζ GF E
  obtain ⟨-, hl0, he, he', hZ⟩ := hT
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hσ (r : ℤ) : 0 < sigmaBar M r := (Annealed.sigmaBar M r).2
  have hE (T : Set (Vec d)) : 0 ≤ E T := volumeAverage_energy_nonneg M.nu_pos.le T w.grad
  obtain ⟨h₁, h₂, -, h₄⟩ := H γ M hM (hγ.trans (min_le_left _ _)) b l (by lia) x t ht hbt ω he he'
    w hw c ζ hζ
  change volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (w.grad y - GF y)) ≤
    C * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + t ^ 2) * E (cube x (l + 2 + b)) +
      C * γ * upperShellSize γ x l ω ^ 2 * E (cube x (l + 2)) at h₄
  change sigmaBar M (l + 2) * _ ≤ C * E (cube x (l + 2 + b)) at h₁
  set N := cubeOscillation (cube x (l + 2 + b)) (l + 2 + b) w.toFun
  set EV := E (cube x (l + 2 + b))
  have hosc (r : ℤ) (v : Vec d → ℝ) : 0 ≤ cubeOscillation (cube x r) r v :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hN : 0 ≤ N := hosc _ _
  have hCE : 0 ≤ C₁ * 18 * C ^ 3 := by positivity
  have hEV : 0 ≤ EV := hE _
  have key : sigmaBar M (l + 2) * (C * N) ^ 2 ≤ C ^ 3 * EV := by
    have := mul_le_mul_of_nonneg_left h₁ (sq_nonneg C)
    linarith only [this]
  have hP : sigmaBar M (l + 2) * vecNormSq ζ ≤ C ^ 3 * EV := by
    have h₃ := h₂ (l + 2) (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩)
    have h₅ : vecNorm ζ ≤ C * N := by linarith only [h₃, hosc (l + 2) w.toFun]
    rw [← vecNorm_sq_eq_vecNormSq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vecNorm_nonneg _) h₅ 2) (hσ _).le).trans key
  have hW : E (cube x (l + 2)) ≤ C₁ * 18 * C ^ 3 * EV := by
    have hsub : cube x (l + 4) ⊆ cube x (l + 2 + b) := TwoLevel.chainA_cube_subset x (by lia)
    have hmem : l + 4 ∈ Finset.Icc (l + 2) (l + 2 + b) := Finset.mem_Icc.2 ⟨by lia, by lia⟩
    have hU := (cube_isDomain x (l + 4)).1
    have h := H₁ M ω x (l + 4) ((he _ hmem).trans (ht.2.trans hεs.2)) (w.restrict hU hsub)
      (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hU hsub hw)
    rw [show l + 4 - 2 = l + 2 by ring] at h
    change E (cube x (l + 2)) ≤ C₁ * (sigmaBar M (l + 4) *
      cubeOscillation (cube x (l + 4)) (l + 4) w.toFun ^ 2) at h
    have h₃ : cubeOscillation (cube x (l + 4)) (l + 4) w.toFun ≤ C * N := by
      linarith only [h₂ _ hmem, vecNorm_nonneg ζ]
    have h₅ : sigmaBar M (l + 4) ≤ 18 * sigmaBar M (l + 2) := by
      refine ((hdiff γ M hM).2 (hγ.trans (min_le_right _ _)) (l + 2) (l + 4) (by lia)).2.1.trans
        (mul_le_mul_of_nonneg_right ?_ (hσ _).le)
      have : (3 : ℝ) ^ (γ * (((l + 4 : ℤ) : ℝ) - ((l + 2 : ℤ) : ℝ))) ≤ (3 : ℝ) ^ (2 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast
        linarith only [hγ.trans (min_le_right _ _), hγ₂.2]
      norm_num at this ⊢
      linarith only [this]
    refine h.trans ?_
    have h₆ : sigmaBar M (l + 4) * cubeOscillation (cube x (l + 4)) (l + 4) w.toFun ^ 2 ≤
        18 * sigmaBar M (l + 2) * (C * N) ^ 2 :=
      mul_le_mul h₅ (pow_le_pow_left₀ (hosc _ _) h₃ 2) (sq_nonneg _)
        (mul_nonneg (by norm_num) (hσ _).le)
    have h₇ := mul_le_mul_of_nonneg_left h₆ hC₁.le
    have h₈ := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ C₁ * 18)
    linarith only [h₇, h₈]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_nonneg hCE hEV
    linarith only [hP, this]
  · have : 0 ≤ C ^ 3 * EV := by positivity
    linarith only [hW, this]
  · have hWl : cube x l ⊆ cube x (l + 2) := TwoLevel.chainA_cube_subset x (by lia)
    have hVl : cube x l ⊆ cube x (l + 2 + b) := TwoLevel.chainA_cube_subset x (by lia)
    have hGF : MemVectorL2 (cube x (l + 2)) GF := TwoLevel.memLp_slope_add_grad x (l + 2) ζ _
    have hGFl : MemVectorL2 (cube x l) GF := hGF.mono_measure (Measure.restrict_mono hWl le_rfl)
    have hwl : MemVectorL2 (cube x l) w.grad :=
      w.grad_memVectorL2.mono_measure (Measure.restrict_mono hVl le_rfl)
    have h₅ := average_energy_le_two_add M.nu_pos.le hwl hGFl
    change E (cube x l) ≤ _ at h₅
    have h₆ := volumeAverage_cube_le_add_nat x l 2 (f := fun y ↦ M.nu * vecNormSq (GF y))
      (fun y ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
      ((compare_integrable_vecNormSq hGF).const_mul M.nu)
    have h₇ := average_affine_energy_le hd M ω x (l + 2) (he'.trans (ht.2.trans hεs.2)) ζ
    have h₈ : (3 : ℝ) ^ (d * 2) = 9 ^ d := by rw [mul_comm, pow_mul]; norm_num
    rw [h₈] at h₆
    have h₉ := mul_le_mul_of_nonneg_left h₇ (by positivity : (0 : ℝ) ≤ 9 ^ d)
    change volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (GF y)) ≤
      9 ^ d * volumeAverage (cube x (l + 2)) (fun y ↦ M.nu * vecNormSq (GF y)) at h₆
    rw [pow_succ]
    linarith only [h₅, h₆, h₉]
  · have hCC : C ≤ C ^ 3 + C₁ * 18 * C ^ 3 := by linarith only [hC3, hCE]
    refine h₄.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (by positivity)) hEV
    · rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (by positivity)) (hE _)

/-- **Lemma 9.5 (comparison).** The constants `C` and `C_exc` depend on `d` and `c_*` only; `b₁`,
`t₁`, `γ₂` depend in addition on `K` and `δ`. If the cell `I = x + □_l` passes the tests `(b, t)` and
the family `w` of solutions on `V_I` has `D_{V_I} ≤ K D_I`, then `c_P D_I ≤ P_I ≤ C K D_I`,
`D_I(w - v) ≤ δ D_I` and `D_{W_I} ≤ C K P_I`, where `P_I = σ̄_{l+2} ∑_a |ζ_a|²` and
`v_a = F(W_I, ζ_a, 0; a_{l+2})`. -/
theorem exists_cell_comparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C Cexc : ℝ, 1 ≤ C ∧ 0 < Cexc ∧ ∀ K δ : ℝ, 1 ≤ K → δ ∈ Set.Ioc 0 (1 / 4) →
    ∃ (b₁ : ℕ) (t₁ γ₂ : ℝ), 2 ≤ b₁ ∧ t₁ ∈ Set.Ioc 0 1 ∧ γ₂ ∈ Set.Ioc 0 1 ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₂ →
    ∀ (b : ℕ) (t : ℝ), b₁ ≤ b → t ∈ Set.Ioc 0 t₁ → Cexc * b * t ≤ 1 →
    ∀ (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d), PassesTests γ M b t x l ω →
    ∀ (ι : Type) [Fintype ι] (w : ι → H1Function (cube x (l + 2 + b))),
      (∀ a, IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube x (l + 2 + b)) (w a) 0) →
    ∀ (c : ι → ℝ) (ζ : ι → Vec d),
      (∀ a, IsAffineMinimizer (cube x (l + 2)) (w a).toFun (c a) (ζ a)) →
    let D := fun T : Set (Vec d) ↦ energyOn M.nu T fun a ↦ (w a).grad
    let GF := fun a ↦ solutionGrad (cube x (l + 2)) (cube_isDomain x (l + 2))
      (coeffField M.nu (l + 2) ω)
      (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) (ζ a) 0
    let P := sigmaBar M (l + 2) * slopeSq ζ
    D (cube x (l + 2 + b)) ≤ K * D (cube x l) →
    cP d * D (cube x l) ≤ P ∧ P ≤ C * K * D (cube x l) ∧
    energyOn M.nu (cube x l) (fun a y ↦ (w a).grad y - GF a y) ≤ δ * D (cube x l) ∧
    D (cube x (l + 2)) ≤ C * K * P := by
  obtain ⟨C, Cexc, εs, γ₀, hC, hCexc, hεs, hγ₀, H⟩ := exists_component_bounds d hd cstar hc
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hcP := cP_pos d
  have hcPi : 1 ≤ (cP d)⁻¹ := (one_le_inv₀ hcP).2 (cP_le_one d)
  have hCC : C ≤ C * (cP d)⁻¹ := le_mul_of_one_le_right hC0.le hcPi
  refine ⟨C * (cP d)⁻¹, Cexc, hC.trans hCC, hCexc, fun K δ hK hδ ↦ ?_⟩
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  set A := C * (2 + C) * K with hAdef
  have hA : 1 ≤ A := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC ?_) hK
    linarith only [hC]
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  set ρ := δ / A with hρdef
  have hρ : 0 < ρ := div_pos hδ.1 hA0
  have hρ1 : ρ ≤ 1 := (div_le_one hA0).2 ((hδ.2.trans (by norm_num)).trans hA)
  have hAρ : A * ρ ≤ δ := (mul_div_cancel₀ δ hA0.ne').le
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3) (by norm_num : -(1 / 2 : ℝ) < 0))
  refine ⟨max 2 n, min εs ρ, min γ₀ (ρ ^ 2), le_max_left _ _,
    ⟨lt_min hεs.1 hρ, (min_le_left _ _).trans hεs.2⟩,
    ⟨lt_min hγ₀.1 (by positivity), (min_le_left _ _).trans hγ₀.2⟩, ?_⟩
  intro γ M hM hγ b t hb ht hbt x l ω hT ι _ w hw c ζ hζ D GF P hbal
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hb3 : (3 : ℝ) ^ (-((b : ℝ) / 2)) ≤ ρ := by
    refine le_trans ?_ hn.le
    rw [← Real.rpow_mul_natCast three_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (n : ℝ) ≤ b := Nat.cast_le.2 ((le_max_right _ _).trans hb)
    linarith only [this]
  have h := fun a ↦ H γ M hM (hγ.trans (min_le_left _ _)) b t ((le_max_left _ _).trans hb)
    ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ hbt x l ω hT (w a) (hw a) (c a) (ζ a) (hζ a)
  have hD (T : Set (Vec d)) : 0 ≤ D T := energyOn_nonneg M.nu_pos.le T _
  have hP0 : 0 ≤ P := mul_nonneg (Annealed.sigmaBar M (l + 2)).2.le (slopeSq_nonneg ζ)
  set R := energyOn M.nu (cube x l) (fun a y ↦ (w a).grad y - GF a y) with hRdef
  have h₁ : P ≤ C * D (cube x (l + 2 + b)) := by
    simp only [P, D, slopeSq, energyOn, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ by simpa only [Finset.mul_sum] using (h a).1
  have h₂ : D (cube x (l + 2)) ≤ C * D (cube x (l + 2 + b)) := by
    simp only [D, energyOn, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ ↦ (h a).2.1
  have h₃ : D (cube x l) ≤ 2 * (9 ^ (d + 1) * P) + 2 * R := by
    simp only [P, D, hRdef, slopeSq, energyOn, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ (h a).2.2.1
  have h₄ : R ≤ C * ((3 : ℝ) ^ (-((b : ℝ) / 2)) + t ^ 2) * D (cube x (l + 2 + b)) +
      C * (γ * upperShellSize γ x l ω ^ 2) * D (cube x (l + 2)) := by
    simp only [D, hRdef, energyOn, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ ↦ (h a).2.2.2
  have hg := gamma_mul_sq_le hγ0 (hγ.trans ((min_le_left _ _).trans hγ₀.2)) hρ.le
    (hγ.trans (min_le_right _ _)) (upperShellSize_nonneg γ x l ω) hT.2.2.2.2
  have h₅ : R ≤ δ * D (cube x l) := remainder_le hC0.le hC0.le (hD _) (hD _) ht.1.le hb3
    (ht.2.trans (min_le_right _ _)) (mul_nonneg hγ0.le (sq_nonneg _)) hg hρ1 h₄ h₂ hbal hAρ
  have h₆ : cP d * D (cube x l) ≤ P := by
    have h₇ : D (cube x l) ≤ 64 * 9 ^ d * P := by
      have h₈ := mul_le_mul_of_nonneg_right hδ.2 (hD (cube x l))
      have h₉ : 0 ≤ (9 : ℝ) ^ d * P := by positivity
      rw [pow_succ] at h₃
      linarith only [h₃, h₅, h₈, h₉]
    rw [cP, inv_mul_le_iff₀ (by positivity)]
    exact h₇
  have h₇ : C * D (cube x (l + 2 + b)) ≤ C * K * D (cube x l) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbal hC0.le
  refine ⟨h₆, (h₁.trans h₇).trans ?_, h₅, (h₂.trans h₇).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hK0.le) (hD _)
  · have h₈ : D (cube x l) ≤ (cP d)⁻¹ * P := by
      rwa [inv_mul_eq_div, le_div_iff₀' hcP]
    exact (mul_le_mul_of_nonneg_left h₈ (by positivity : 0 ≤ C * K)).trans_eq (by ring)

end ScalarMultifractal.Thin.Block
