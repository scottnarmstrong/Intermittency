module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Size
public import QuenchedIntermittency.Lower.Cells.Good
public import ScalarMultifractal.Dimension.Local.Setting.Objects
public import ScalarMultifractal.Forced.Comparison.Stream
public import ScalarMultifractal.Frozen.Defs.cubeCells
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Frozen.pathError_eq_cubeError
import ScalarMultifractal.Dimension.Local.Dirichlet
import ScalarMultifractal.Dimension.Local.Setting.Geometry
import ScalarMultifractal.Forced.Comparison.Cells
import ScalarMultifractal.Forced.Comparison.Remainder
import ScalarMultifractal.Forced.Cube.Slope

/-! # The local comparison with a source, for a cutoff field (Lemma 13.7)

Source: `sections/14-forced.tex:215-238`, for a solution with the field `a_m`, a load, and the
errors with every top (T1). `Forced.Comparison.Main` passes to a general stream. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency
open ScalarMultifractal.Dimension.Local

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The constants of Steps 1 to 3: `N = M(V; φ)`, `m = M(W; φ - F)`, `t = 3^{-b/4}`, `Y`, `Y'` the
energies on `V` and `W`, `D = 3^{db}`, `P = σ̄ Φ²`, `h = ε₂⁻¹`. -/
private theorem energy_arith {Cs C₃ C₄ K σ N Φ e h x E m t Y Y' D R g z B : ℝ} (hCs : 1 ≤ Cs)
    (hC₃ : 0 ≤ C₃)
    (hC₄ : 1 ≤ C₄) (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hN : 0 ≤ N) (hΦ : 0 ≤ Φ) (he : 0 ≤ e)
    (heh : e * h = 1) (hh : 1 ≤ h)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (ht : 0 ≤ t) (hY : 0 ≤ Y) (hD : 0 ≤ D) (hg : 0 ≤ g)
    (hosc : σ * N ^ 2 ≤ Cs * (Y + σ * Φ ^ 2)) (hslope : x ≤ Cs * (N + h * Φ))
    (hexc : E ≤ Cs * (t + e) * (N + h * Φ)) (hmE : m ≤ E + C₃ * e * x) (hY' : Y' ≤ D * Y)
    (hR : R ^ 2 ≤ K * g * z ^ 2)
    (hB : B ≤ C₄ * (σ * m ^ 2 + σ * Φ ^ 2 + R ^ 2 * (Y' + σ * Φ ^ 2))) :
    σ * x ^ 2 ≤ 4 * Cs ^ 3 * (Y + h ^ 2 * (σ * Φ ^ 2)) ∧
      B ≤ C₄ * (8 * Cs ^ 3 * (1 + C₃) ^ 2 + 1 + K) * ((t ^ 2 + e ^ 2 + D * g * z ^ 2) * Y +
        (h ^ 2 * t ^ 2 + 1 + g * z ^ 2) * (σ * Φ ^ 2)) := by
  set P := σ * Φ ^ 2 with hP
  have hP0 : 0 ≤ P := by positivity
  have hCs0 : 0 ≤ Cs := zero_le_one.trans hCs
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  set S := N + h * Φ with hS
  have hS0 : 0 ≤ S := by positivity
  have hh2 : P ≤ h ^ 2 * P := le_mul_of_one_le_left hP0 (one_le_pow₀ hh)
  have h₁ : σ * S ^ 2 ≤ 4 * Cs * (Y + h ^ 2 * P) := by
    have a := mul_nonneg hσ (sq_nonneg (N - h * Φ))
    have b : h ^ 2 * P ≤ Cs * (h ^ 2 * P) := le_mul_of_one_le_left (by positivity) hCs
    have c := mul_le_mul_of_nonneg_left hh2 hCs0
    have e' : 0 ≤ Cs * Y := by positivity
    rw [hP] at *
    linarith only [a, b, c, e', hosc]
  have hx2 : σ * x ^ 2 ≤ 4 * Cs ^ 3 * (Y + h ^ 2 * P) := by
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hslope 2) hσ
    have b := mul_le_mul_of_nonneg_left h₁ (sq_nonneg Cs)
    linarith only [a, b]
  refine ⟨hx2, ?_⟩
  have hm' : m ≤ Cs * (1 + C₃) * (t + e) * S := by
    have a := mul_le_mul_of_nonneg_left hslope (mul_nonneg hC₃ he)
    have b : 0 ≤ Cs * C₃ * t * S := by positivity
    linarith only [hmE, hexc, a, b]
  have hm2 : σ * m ^ 2 ≤ 8 * Cs ^ 3 * (1 + C₃) ^ 2 * ((t ^ 2 + e ^ 2) * (Y + h ^ 2 * P)) := by
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hm' 2) hσ
    have b := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (Cs * (1 + C₃)) ^ 2 * (t + e) ^ 2)
    have c : (t + e) ^ 2 ≤ 2 * (t ^ 2 + e ^ 2) := by linarith only [sq_nonneg (t - e)]
    have c' := mul_le_mul_of_nonneg_left c
      (by positivity : 0 ≤ (Cs * (1 + C₃)) ^ 2 * (4 * Cs * (Y + h ^ 2 * P)))
    linarith only [a, b, c']
  have heq : (t ^ 2 + e ^ 2) * (Y + h ^ 2 * P) = (t ^ 2 + e ^ 2) * Y + (h ^ 2 * t ^ 2 + 1) * P := by
    linear_combination P * (e * h + 1) * heh
  have hR' : R ^ 2 * (Y' + P) ≤ K * (D * g * z ^ 2 * Y + g * z ^ 2 * P) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hY' le_rfl) (sq_nonneg R)).trans ?_
    exact (mul_le_mul_of_nonneg_right hR (by positivity)).trans_eq (by ring)
  rw [heq] at hm2
  set K₁ := 8 * Cs ^ 3 * (1 + C₃) ^ 2
  have hK₁ : 0 ≤ K₁ := by positivity
  set U := (t ^ 2 + e ^ 2) * Y + (h ^ 2 * t ^ 2 + 1) * P
  set V := D * g * z ^ 2 * Y + g * z ^ 2 * P
  have hU : P ≤ U := by
    have a : 0 ≤ (t ^ 2 + e ^ 2) * Y + h ^ 2 * t ^ 2 * P := by positivity
    simp only [U]
    linarith only [a]
  have hV : 0 ≤ V := by positivity
  refine hB.trans ?_
  rw [mul_assoc C₄, show (t ^ 2 + e ^ 2 + D * g * z ^ 2) * Y + (h ^ 2 * t ^ 2 + 1 + g * z ^ 2) *
    P = U + V by
    simp only [U, V]; ring]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC₄)
  have a := mul_nonneg hK (hP0.trans hU)
  have b := mul_nonneg hK₁ hV
  linarith only [hm2, hR', hU, hV, a, b]

/-- The `q`th powers of Step 4: `T` is the average for the window, `s = 3^{-b/2}`, `f = ε₂⁻²`. -/
private theorem power_arith {C T Y P s e f D D' g z q : ℝ} (hC : 1 ≤ C) (hT : 0 ≤ T) (hY : 0 ≤ Y)
    (hP : 0 ≤ P)
    (hs : 0 ≤ s) (he : 0 ≤ e) (hf : 0 ≤ f) (hD : 0 ≤ D) (hD' : D ^ q ≤ D') (hg : 0 ≤ g) (hz : 0 ≤ z)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (2 * (C * (Y + f * P))) ^ q * T +
        (2 * (C * ((s + e ^ 2 + D * g * z ^ 2) * Y + (f * s + 1 + g * z ^ 2) * P))) ^ q ≤
      2 * C * (T + s ^ q + e ^ (2 * q) + D' * g ^ q * z ^ (2 * q)) * Y ^ q +
        2 * C * (f ^ q * (T + s ^ q) + 1 + g ^ q * z ^ (2 * q)) * P ^ q := by
  have hq0 := hq.1.le
  have hadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ q ≤ a ^ q + b ^ q :=
    Real.rpow_add_le_add_rpow ha hb hq0 hq.2.le
  have hsq {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ q = a ^ (2 * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha, Nat.cast_ofNat]
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCq : (2 * C) ^ q ≤ 2 * C :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [hC]) hq.2.le).trans_eq (Real.rpow_one _)
  have hYq := Real.rpow_nonneg hY q
  have hPq := Real.rpow_nonneg hP q
  have h₁ : (Y + f * P) ^ q ≤ Y ^ q + f ^ q * P ^ q :=
    (hadd hY (by positivity)).trans_eq (by rw [Real.mul_rpow hf hP])
  have h₂ : ((s + e ^ 2 + D * g * z ^ 2) * Y + (f * s + 1 + g * z ^ 2) * P) ^ q ≤
      (s ^ q + e ^ (2 * q) + D' * g ^ q * z ^ (2 * q)) * Y ^ q +
        (f ^ q * s ^ q + 1 + g ^ q * z ^ (2 * q)) * P ^ q := by
    refine (hadd (by positivity) (by positivity)).trans ?_
    rw [Real.mul_rpow (by positivity) hY, Real.mul_rpow (by positivity) hP]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hYq) (mul_le_mul_of_nonneg_right ?_ hPq)
    · refine ((hadd (by positivity) (by positivity)).trans (add_le_add (hadd hs (by positivity))
        le_rfl)).trans ?_
      rw [hsq he, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hD hg, hsq hz]
      gcongr
    · refine ((hadd (by positivity) (by positivity)).trans
        (add_le_add (hadd (by positivity) zero_le_one) le_rfl)).trans_eq ?_
      rw [Real.mul_rpow hf hs, Real.one_rpow, Real.mul_rpow hg (by positivity), hsq hz]
  have hmul {a : ℝ} (ha : 0 ≤ a) : (2 * (C * a)) ^ q = (2 * C) ^ q * a ^ q := by
    rw [← mul_assoc, Real.mul_rpow (by positivity) ha]
  rw [hmul (by positivity), hmul (by positivity)]
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul hCq h₁ (by positivity) (by positivity)) hT
  have h₄ := mul_le_mul hCq h₂ (by positivity) (by positivity)
  linarith only [h₃, h₄]

/-- **Lemma 13.7 for the field `a_m`** and a solution `φ` of `-∇·a_m∇φ = ∇·F` on
`V_I = x + □_{l+2+b}` whose load has size at most `Φ`, under the errors with every top (T1). The
constants `k`, `ε_*`, `C_exc` depend only on `d`, and `C_cmp`, `γ₀` only on `d` and `c_*`. -/
theorem cutoffComparison (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ (k : ℕ) (εs Cexc : ℝ), 4 ≤ k ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ Cexc ∧
    ∀ {cstar : ℝ}, 0 < cstar → ∃ Ccmp γ₀ : ℝ, 1 ≤ Ccmp ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (ε₂ q : ℝ), k + 4 ≤ b → ε₂ ∈ Set.Ioc 0 εs → Cexc * b * ε₂ ≤ 1 → q ∈ Set.Ioo 0 1 →
    ∀ (ω : ℤ → ShellField d) (l m n : ℤ) (hn : n ≤ l) (z : Fin d → ℤ), l + 2 + b ≤ m →
      LowTopErrors M ω ε₂ b l z →
    let x := latticePt l z
    let L := l + 2 + (b : ℤ)
    ∀ (φ : H1Function (cube x L)) (F : Vec d → Vec d) (Φ : ℝ), 0 ≤ Φ → MemVectorL2 (cube x L) F →
    IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x L) φ F →
    (∀ r ∈ Finset.Icc (l + 2) L, sizeDelta (sigmaBar M) r (cube x r) F ≤ ENNReal.ofReal Φ) →
    let y := fun Q : Set (Vec d) ↦ volumeAverage Q fun p ↦ M.nu * vecNormSq (φ.grad p)
    let T := ((cubeCells z l n hn).card : ℝ)⁻¹ *
      ∑ Q ∈ cubeCells z l n hn, Matrix.trace (windowEnergyTensor M x (l + 2) Q ω) ^ q
    let Z := shellFieldSize γ x l (shellBand ω (l + 2) m)
    ((cubeCells z l n hn).card : ℝ)⁻¹ * ∑ Q ∈ cubeCells z l n hn, y Q ^ q ≤
      Ccmp * (T + (3 : ℝ) ^ (-((b : ℝ) * q / 2)) + ε₂ ^ (2 * q) +
          (3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * γ ^ q * Z ^ (2 * q)) * y (cube x L) ^ q +
        Ccmp * (ε₂ ^ (-(2 * q)) * (T + (3 : ℝ) ^ (-((b : ℝ) * q / 2))) + 1 + γ ^ q * Z ^ (2 * q)) *
          (sigmaBar M (l + 2) * Φ ^ 2) ^ q := by
  obtain ⟨k, εs, Cexc, Cs, hk, hεs, hCexc, hCs, H₁⟩ := foCube_slope d
  obtain ⟨C₃, hC₃, H₃⟩ := exists_affine_dirichlet d hd
  obtain ⟨C₄, hC₄, H₄⟩ := loadedCube_remainder_energy d
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  refine ⟨k, εs, Cexc, hk, hεs, hCexc, fun {cstar} hcstar ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := H₁ hcstar
  obtain ⟨γ₂, hγ₂, hdiff⟩ := hdiff cstar hcstar
  let K : ℝ := (3 / 2 * cstar ^ (-(1 / 2 : ℝ))) ^ 2
  have hK : 0 ≤ K := sq_nonneg _
  set C := 4 * Cs ^ 3 + C₄ * (8 * Cs ^ 3 * (1 + C₃) ^ 2 + 1 + K) with hCdef
  have hCs3 : 1 ≤ Cs ^ 3 := one_le_pow₀ hCs
  have hC5 : 0 ≤ C₄ * (8 * Cs ^ 3 * (1 + C₃) ^ 2 + 1 + K) := by positivity
  have hC : 1 ≤ C := by linarith only [hCdef, hCs3, hC5]
  refine ⟨2 * C, min γ₁ γ₂, by linarith only [hC], lt_min hγ₁ hγ₂.1, ?_⟩
  intro γ M hM hγ b ε₂ q hb hε hsmall hq ω l m n hn z hm ht x L φ F Φ hΦ hF hφ hload y T Z
  have hγ₀ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hε1 : ε₂ ≤ 1 := hε.2.trans hεs.2
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hlL : l + 2 ≤ L := by lia
  have hW : l + 2 ∈ Finset.Icc (l + 2) L := Finset.mem_Icc.2 ⟨le_rfl, hlL⟩
  have hWV : cube x (l + 2) ⊆ cube x L := TwoLevel.chainA_cube_subset x hlL
  have hosc (i : ℤ) (f : Vec d → ℝ) : 0 ≤ cubeOscillation (cube x i) i f :=
    mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have hy (Q : Set (Vec d)) : 0 ≤ y Q := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
  -- Step 1
  obtain ⟨h₁, h₂, h₃⟩ :=
    H₁ M hM (hγ.trans (min_le_left _ _)) b ε₂ hb hε hsmall ω l m z hm ht φ F Φ hΦ hF hφ hload
  let u : H1Function (cube x (l + 2)) := φ.restrict (cube_isDomain x (l + 2)).1 hWV
  have hu : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x (l + 2)) u F :=
    isDivFormWeakSolutionOn_restrict (cube_isDomain x (l + 2)).1 hWV hφ
  obtain ⟨c, hc⟩ := TwoLevel.affineMinimizer_toLp (cube_isDomain x (l + 2)) u.memL2
  set ζ := affineSlope (cube x (l + 2)) (cube_isDomain x (l + 2)) (u.memL2.toLp u.toFun)
  -- Step 2
  have he := ht (l + 2) hW (l + 2) le_rfl
  have he' := he
  rw [pathError_eq_cubeError M ∅ ω _ le_rfl, pathCentre_empty] at he'
  obtain ⟨G, hG, hGg, hosG⟩ := H₃ M ω x (l + 2) (he'.trans hε1) ζ
  have hmE := (hosG φ.toFun u.memL2 c hc).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he' hC₃.le) (vecNorm_nonneg ζ)))
  -- Step 3
  have hen := H₄ M ω γ x (hlL.trans hm) ((ht (l + 2) hW m (hlL.trans hm)).trans hε1)
    (he.trans hε1) u G F
    (hF.mono_measure (Measure.restrict_mono hWV le_rfl)) Φ hΦ (hload _ hW) hu hG
  have hR : ((sigmaBar M (l + 2))⁻¹ * (3 : ℝ) ^ (γ * ((l + 2 : ℤ) : ℝ)) * Z) ^ 2 ≤
    K * γ * Z ^ 2 := by
    have h := ((hdiff γ M hM).2 (hγ.trans (min_le_right _ _)) (l + 2) (l + 2) le_rfl).2.2
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow _ (Real.sqrt γ), Real.sq_sqrt hγ₀.le] at h'
    rw [mul_pow _ Z]
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
  have hY' := volumeAverage_cube_le_add_nat x (l + 2) b (f := fun p ↦ M.nu * vecNormSq (φ.grad p))
    (fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
    ((compare_integrable_vecNormSq φ.grad_memVectorL2).const_mul M.nu)
  obtain ⟨hA, hB⟩ := energy_arith hCs hC₃.le hC₄ hK hσ.le (hosc L φ.toFun) hΦ hε.1.le
    (mul_inv_cancel₀ hε.1.ne')
    ((one_le_inv₀ hε.1).2 hε1) (vecNorm_nonneg ζ) (hosc (l + 2) _) (by positivity) (hy (cube x L))
    (by positivity) hγ₀.le h₁ (h₂ c ζ hc) h₃ hmE hY' hR hen
  -- Step 4
  have hP : 0 ≤ sigmaBar M (l + 2) * Φ ^ 2 := by positivity
  have hs : ((3 : ℝ) ^ (-((b : ℝ) / 4))) ^ 2 = (3 : ℝ) ^ (-((b : ℝ) / 2)) := by
    rw [← Real.rpow_mul_natCast three_pos.le]
    congr 1
    push_cast
    ring
  rw [hs] at hB
  have hgrad : volumeAverage (cube x l)
    (fun p ↦ M.nu * vecNormSq (φ.grad p - solutionGrad (cube x (l + 2))
      (cube_isDomain x (l + 2)) (coeffField M.nu (l + 2) ω)
      (coeffField_isUniformlyElliptic M.nu_pos (l + 2) ω (cube_isDomain x (l + 2)).2.1) ζ 0 p)) =
      volumeAverage (cube x l) fun p ↦ M.nu * vecNormSq (u.grad p - G.grad p) := by
    refine congrArg (_ * ·) (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (TwoLevel.chainA_cube_subset x (by lia : l ≤ l + 2)) hGg] with p hp
    rw [hp]
    rfl
  rw [vecNorm_sq_eq_vecNormSq] at hA
  have hYP : 0 ≤ y (cube x L) + ε₂⁻¹ ^ 2 * (sigmaBar M (l + 2) * Φ ^ 2) := add_nonneg (hy _)
    (by positivity)
  have hsum := average_energy_rpow_le M ω hn (by lia : l ≤ l + 2) z u.grad_memVectorL2 ζ hq
    (hA.trans (mul_le_mul_of_nonneg_right (by linarith only [hCdef, hC5] : 4 * Cs ^ 3 ≤ C) hYP))
    (hgrad.trans_le (hB.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hCdef, hCs3] : C₄ * (8 * Cs ^ 3 * (1 + C₃) ^ 2 + 1 + K) ≤ C)
      (add_nonneg (mul_nonneg (by positivity) (hy _)) (by positivity)))))
  have hD : ((3 : ℝ) ^ (d * b)) ^ q ≤ (3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_three, Nat.cast_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only) (Nat.cast_nonneg d)) hq.1.le)
  have hs' : ((3 : ℝ) ^ (-((b : ℝ) / 2))) ^ q = (3 : ℝ) ^ (-((b : ℝ) * q / 2)) := by
    rw [← Real.rpow_mul zero_le_three]
    congr 1
    ring
  have hf : (ε₂⁻¹ ^ 2) ^ q = ε₂ ^ (-(2 * q)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hε.1.le), Real.inv_rpow hε.1.le,
      Real.rpow_neg hε.1.le,
      Nat.cast_ofNat]
  have hT : 0 ≤ T := mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ ↦
    Real.rpow_nonneg (trace_windowEnergyTensor_nonneg M x (l + 2) Q ω) q)
  have h :=
    hsum.trans (power_arith hC hT (hy _) hP (by positivity) hε.1.le (by positivity) (by
    positivity) hD
    hγ₀.le (shellFieldSize_nonneg γ x l _) hq)
  rw [hs', hf] at h
  exact h

end ScalarMultifractal.Forced
