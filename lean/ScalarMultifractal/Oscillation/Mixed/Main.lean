module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidSolution
public import ScalarMultifractal.Oscillation.Window.Cell
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Exponents.Joining.Main.Limit
import IntermittentField.Exponents.Oscillation.Limit.Main
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Ext.Join.StructureLimit
import IntermittentField.Ext.Scale.FaceGe
import IntermittentField.Inviscid.Limit.Dict
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Oscillation.Mixed.Growth
import ScalarMultifractal.Oscillation.Mixed.Limit
import ScalarMultifractal.Oscillation.Mixed.Viscous

/-!
# The mixed estimate

`sections/06-pressure.tex:114-119`, (e.pr.mixed): for `γ ≤ γ₀`, `1 ≤ p ≤ P`, the cells `I` of scale `-m` which meet a
compact `K ⊆ D`, `m ≥ m₁(K, γ)` and `h ≤ j ≤ 8m`,
`(E L_j(I)^p)^{1/p} ≤ C (m+3)^C 3^{j/2} (E M(U_*; u)^p)^{1/p} + C 3^{-2m}`,
for one cell (`exists_mixed`) and for a weighted sum over cells (`exists_mixed_sum`), the form of the middle band in
`Depth.exists_recursion_of_bands` with `β = 1/2`. The order `t = max {4d, P} + 1` of the fine factor is internal.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField Filter Topology
  ScalarMultifractal.Oscillation.Window
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Mixed

/-- The moments of `M(U; u^ν)` converge to that of `M(U; u⁰)` for a cube `U ⊆ D` of scale `l + j_d + 4`, centred on the
lattice of scale `l`. -/
private theorem exists_tendsto_oscillation_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ {p : ℝ}, 0 ≤ p → ∀ (jd : ℕ) (ξ : Vec d) (l : ℤ) (z : Fin d → ℤ),
    cube (latticePt l z) (l + jd + 4) ⊆ cube 0 0 →
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube (latticePt l z) (l + jd + 4))
        (l + jd + 4) (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
          (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0))
      (𝓝 (∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube (latticePt l z) (l + jd + 4)) (l + jd + 4)
        (inviscidSolution 0 ξ ω)) ^ p ∂M.P.toMeasure)) := by
  obtain ⟨γ₀, hγ₀, H⟩ := exosc_sum_limit_cube d hd cstar hcstar
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot p hp jd ξ l z hU ↦ ?_⟩
  have e : ((jd + 4 : ℕ) : ℤ) - -l = l + jd + 4 := by push_cast; ring
  have h := H γ hγ hle M hM hrot p hp (jd + 4) ξ (-l) {z} (fun _ ↦ 1) (fun v hv ↦ by
    rw [Finset.mem_singleton.1 hv, neg_neg, e]
    exact ⟨zero_le_one, hU⟩)
  simp only [Finset.sum_singleton, one_mul, neg_neg, e] at h
  simpa only [ENNReal.ofReal_rpow_of_nonneg (exosc_cubeOscillation_nonneg _ _ _) hp] using h

/-- A bound `a_i^{1/p} ≤ A b_i^{1/p} + c` passes to the weighted norms, if the weights sum to at most one. -/
private theorem rpow_sum_le_of_rpow_le {ι : Type*} (S : Finset ι) {w a b : ι → ℝ≥0∞} (hw : ∑ i ∈ S, w i ≤ 1) {p : ℝ}
    (hp : 1 ≤ p) {A c : ℝ≥0∞} (h : ∀ i ∈ S, a i ^ (1 / p) ≤ A * b i ^ (1 / p) + c) :
    (∑ i ∈ S, w i * a i) ^ (1 / p) ≤ A * (∑ i ∈ S, w i * b i) ^ (1 / p) + c := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv : 0 ≤ 1 / p := by positivity
  have hroot : ∀ x : ℝ≥0∞, (x ^ (1 / p)) ^ p = x := fun x ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hroot' : ∀ x : ℝ≥0∞, (x ^ p) ^ (1 / p) = x := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hterm : ∀ i ∈ S, w i * a i ≤ (A * (w i * b i) ^ (1 / p) + c * w i ^ (1 / p)) ^ p := fun i hi ↦ by
    rw [← hroot (w i * a i), ENNReal.mul_rpow_of_nonneg _ _ hinv, ENNReal.mul_rpow_of_nonneg _ _ hinv]
    refine ENNReal.rpow_le_rpow ((mul_le_mul' le_rfl (h i hi)).trans_eq (by ring)) hp0.le
  refine (ENNReal.rpow_le_rpow (Finset.sum_le_sum hterm) hinv).trans ((ENNReal.Lp_add_le _ _ _ hp).trans ?_)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hroot, ← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ hinv, hroot']
  exact add_le_add le_rfl (mul_le_of_le_one_right' (ENNReal.rpow_le_one hw hinv))

/-- **The mixed estimate (e.pr.mixed)** at `ν = 0`. `j_d` depends on `d`, the threshold `γ₀` on the data and `P`, the
constant `C` also on `γ`, and `m₁` also on `K`; `h = blockLength κ γ`, `g = h + ⌈2 log₃(9m + 10)⌉`, `l_* = 2 - m + g`,
`z_* = 3^{l_*} z` is a lattice point nearest to the centre of `I = 3^{-m} y + □_{-m}`, and `U_* = z_* + □_{l_* + j_d + 4}`. -/
theorem exists_mixed (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ jd : ℕ, 1 ≤ jd ∧ ∀ P : ℝ, 1 ≤ P → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 → ∃ m₁ : ℕ, ∀ p : ℝ, 1 ≤ p → p ≤ P →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m j : ℕ, m₁ ≤ m → (blockLength κ γ).toNat ≤ j → j ≤ 8 * m →
    ∀ g : ℤ, g = (blockLength κ γ).toNat + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉ →
    ∀ y : Fin d → ℤ, (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ∩ K).Nonempty →
    ∀ z : Fin d → ℤ, (∀ i, |latticePt (-(m : ℤ)) y i - (3 : ℝ) ^ (2 - (m : ℤ) + g) * z i| ≤
      (3 : ℝ) ^ (2 - (m : ℤ) + g) / 2) →
    let Us := cube (latticePt (2 - (m : ℤ) + g) z) (2 - (m : ℤ) + g + jd + 4)
    Us ⊆ cube 0 0 ∧ ∀ ξ : Vec d, vecNorm ξ = 1 →
    (∫⁻ ω, cellMax y (-(m : ℤ)) (-((m : ℤ) + j))
        (fun c ↦ matVecMul (inviscidCellMatrix 0 c (-((m : ℤ) + j)) ω) ξ) ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
      ENNReal.ofReal (C * ((m : ℝ) + 3) ^ C * (3 : ℝ) ^ (1 / 2 * (j : ℝ))) *
        (∫⁻ ω, ENNReal.ofReal (cubeOscillation Us (2 - (m : ℤ) + g + jd + 4) (inviscidSolution 0 ξ ω)) ^ p
          ∂M.P.toMeasure) ^ (1 / p) +
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * (m : ℝ)))) := by
  obtain ⟨jd, hjd, HV⟩ := exists_mixed_viscous d hd hcstar hκ
  refine ⟨jd, hjd, fun P hP ↦ ?_⟩
  set t : ℝ := max (4 * (d : ℝ)) P + 1 with ht
  have hPt : P ≤ t := (le_max_right (4 * (d : ℝ)) P).trans (by linarith only [ht])
  have hdt : 4 * (d : ℝ) ≤ t := (le_max_left (4 * (d : ℝ)) P).trans (by linarith only [ht])
  have ht1 : 1 ≤ t := hP.trans hPt
  have ht0 : 0 < t := by linarith only [ht1]
  obtain ⟨γ₁, hγ₁, HV⟩ := HV P t hP hPt
  obtain ⟨γ₂, hγ₂, HL⟩ := exists_lintegral_cellMax_le_of_tendsto d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, HO⟩ := exists_tendsto_oscillation_moment d hd cstar hcstar.1
  obtain ⟨γ₄, hγ₄, HS⟩ := exjoin_structure_limit d hd cstar hcstar
  obtain ⟨γ₅, hγ₅, HF⟩ := scale_face d hd cstar hcstar
  obtain ⟨γ₆, hγ₆, HG⟩ := exists_inviscidStructureFn_depth_le d hd cstar hcstar ht1
  obtain ⟨γ₇, hγ₇, -, HT⟩ := exconv_blockLength_threshold hκ.1 1 one_pos
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min γ₅ (min γ₆ (min γ₇ 1))), by positivity, fun γ hγ hle ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅, h₆, h₇, h₈⟩ := hle
  obtain ⟨C, hC, HV⟩ := HV γ hγ h₁
  obtain ⟨S, hS, HG⟩ := HG γ hγ h₆
  have hh : (0 : ℝ) < blockLength κ γ := zero_lt_one.trans_le (HT γ hγ h₇).1
  set e : ℝ := 30 + (d + γ) with he
  have he0 : 0 ≤ e := by positivity
  set C' : ℝ := max 1 C * max 1 S + e with hC'
  have hCC' : C ≤ C' := by
    have h1 := le_mul_of_one_le_right (show 0 ≤ max 1 C by positivity) (le_max_left 1 S)
    linarith only [h1, le_max_right 1 C, he0, hC']
  refine ⟨C', hC.trans_le hCC', fun K hK hKD ↦ ?_⟩
  obtain ⟨m₁, HV⟩ := HV K hK hKD
  refine ⟨m₁, ?_⟩
  intro p hp hpP M hM hrot m j hm hhj hj g hg y hy z hz Us
  have hp0 : 0 < p := by linarith only [hp]
  have hq : 0 < p / t := by positivity
  have hU : Us ⊆ cube 0 0 := (HV p hp hpP M hM hrot m j hm hhj hj g hg y hy z hz).1
  refine ⟨hU, fun ξ hξ ↦ ?_⟩
  have hyD : cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ⊆ cube 0 0 := by
    obtain ⟨x, hx, hxK⟩ := hy
    have h0 : latticePt 0 (0 : Fin d → ℤ) = 0 := by ext; simp [latticePt]
    have h := Cells.cube_subset_of_mem (show -(m : ℤ) ≤ 0 by omega) (w := 0) (by rw [h0]; exact hKD hxK) hx
    rwa [h0] at h
  let b : Fin d := ⟨0, by omega⟩
  have hb : vecNorm (Pi.single b 1 : Vec d) = 1 := by simp [vecNorm]
  set S₀ := inviscidStructureFn M (Pi.single b 1) t (2 + j) (by omega) with hS₀
  have hS₀le : S₀ ≤ ENNReal.ofReal (S * (3 : ℝ) ^ (t / 4 * j)) := HG M hM hrot _ hb j
  have hS₀pos : S₀ ≠ 0 := fun h ↦ by
    have h' := (HF γ hγ h₅ M hM hrot _ hb t ht1).2 (2 + j) (by omega)
    rw [← hS₀, h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h'
    exact absurd h' (not_le.2 (by positivity))
  have hSlim := HS γ hγ h₄ M hM hrot _ hb t ht0 (2 - m) (-((m : ℤ) + j)) (by omega)
  have hcongr : ∀ (N : ℤ) (h : N = 2 + j) (hN : 2 ≤ N), inviscidStructureFn M (Pi.single b 1) t N hN = S₀ := by
    rintro _ rfl _
    rfl
  rw [hcongr _ (by ring)] at hSlim
  set K₁ : ℝ := C * ((m : ℝ) + 3) ^ (e * p) * (3 : ℝ) ^ ((d : ℝ) * j * p / t) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  have hSq : S₀ ^ (p / t) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le (hS₀le.trans_lt ENNReal.ofReal_lt_top).ne
  have hSq0 : S₀ ^ (p / t) ≠ 0 := fun h ↦ hS₀pos ((ENNReal.rpow_eq_zero_iff_of_pos hq).1 h)
  have hlim := (ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K₁)
      ((ENNReal.continuous_rpow_const (y := p / t)).tendsto _ |>.comp hSlim) (Or.inr ENNReal.ofReal_ne_top))
    (Or.inl (mul_ne_zero (ENNReal.ofReal_pos.2 hK₁0).ne' hSq0)) (HO γ hγ h₃ M hM hrot hp0.le jd ξ (2 - m + g) z hU)
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSq))).add
    (tendsto_const_nhds (x := ENNReal.ofReal ((C * (3 : ℝ) ^ (-(2 * (m : ℝ)))) ^ p)))
  have hX := HL γ hγ h₂ M hM hrot y (show -((m : ℤ) + j) ≤ -(m : ℤ) by omega) hyD ξ hp0.le hlim
    ((exjmain_eventually_molecular γ cstar (-((m : ℤ) + j) + 2) (inv_pos.2 hh)).mono fun ν hν ↦
      (HV p hp hpP { M with nu := ν.1, nu_pos := ν.2 } hM hrot m j hm hhj hj g hg y hy z hz).2 hν b ξ hξ)
  set G := ∫⁻ ω, ENNReal.ofReal (cubeOscillation Us (2 - (m : ℤ) + g + jd + 4) (inviscidSolution 0 ξ ω)) ^ p
    ∂M.P.toMeasure
  have hcoef : ENNReal.ofReal K₁ * S₀ ^ (p / t) ≤
      ENNReal.ofReal (C' * ((m : ℝ) + 3) ^ C' * (3 : ℝ) ^ (1 / 2 * (j : ℝ))) ^ p := by
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hS₀le hq.le)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ← ENNReal.ofReal_mul hK₁0.le]
    exact ENNReal.ofReal_le_ofReal (mixed_coeff_le hS.le he0 ht1 hdt hp m j)
  have hinv : 0 ≤ 1 / p := by positivity
  refine (ENNReal.rpow_le_rpow (hX.trans (add_le_add (mul_le_mul' hcoef le_rfl) le_rfl)) hinv).trans
    ((ENNReal.rpow_add_le_add_rpow _ _ hinv ((div_le_one hp0).2 hp)).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [ENNReal.mul_rpow_of_nonneg _ _ hinv, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hinv, ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne',
      Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCC' (by positivity))

/-- **The middle band of the recursion**: the mixed estimate for finitely many cells `I = 3^{-m} y + □_{-m}`, `y ∈ S`, which
meet `K`, with weights `w` of sum at most one (`w = |I|`) and a nearest lattice point `z y` for each of them. The left side
is `b j` and the bound is the middle-band premise of `Depth.exists_recursion_of_bands`, with `β = 1/2`, `C₂ = C₃ = C` and
`V' = (∑_y w_y E M(U_*(y); u)^p)^{1/p}`. -/
theorem exists_mixed_sum (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ jd : ℕ, 1 ≤ jd ∧ ∀ P : ℝ, 1 ≤ P → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 → ∃ m₁ : ℕ, ∀ p : ℝ, 1 ≤ p → p ≤ P →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℕ, m₁ ≤ m → ∀ g : ℤ, g = (blockLength κ γ).toNat + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉ →
    ∀ (S : Finset (Fin d → ℤ)) (z : (Fin d → ℤ) → Fin d → ℤ) (w : (Fin d → ℤ) → ℝ≥0∞), ∑ y ∈ S, w y ≤ 1 →
    (∀ y ∈ S, (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ∩ K).Nonempty ∧
      ∀ i, |latticePt (-(m : ℤ)) y i - (3 : ℝ) ^ (2 - (m : ℤ) + g) * z y i| ≤ (3 : ℝ) ^ (2 - (m : ℤ) + g) / 2) →
    ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ j : ℕ, (blockLength κ γ).toNat ≤ j → j ≤ 8 * m →
    (∑ y ∈ S, w y * ∫⁻ ω, cellMax y (-(m : ℤ)) (-((m : ℤ) + j))
        (fun c ↦ matVecMul (inviscidCellMatrix 0 c (-((m : ℤ) + j)) ω) ξ) ^ p ∂M.P.toMeasure) ^ (1 / p) ≤
      ENNReal.ofReal (C * ((m : ℝ) + 3) ^ C * (3 : ℝ) ^ (1 / 2 * (j : ℝ))) *
        (∑ y ∈ S, w y * ∫⁻ ω, ENNReal.ofReal (cubeOscillation
          (cube (latticePt (2 - (m : ℤ) + g) (z y)) (2 - (m : ℤ) + g + jd + 4)) (2 - (m : ℤ) + g + jd + 4)
          (inviscidSolution 0 ξ ω)) ^ p ∂M.P.toMeasure) ^ (1 / p) +
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * (m : ℝ)))) := by
  obtain ⟨jd, hjd, H⟩ := exists_mixed d hd cstar hcstar κ hκ
  refine ⟨jd, hjd, fun P hP ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H P hP
  refine ⟨γ₀, hγ₀, fun γ hγ hle ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H γ hγ hle
  refine ⟨C, hC, fun K hK hKD ↦ ?_⟩
  obtain ⟨m₁, H⟩ := H K hK hKD
  refine ⟨m₁, fun p hp hpP M hM hrot m hm g hg S z w hw hS ξ hξ j hhj hj ↦ rpow_sum_le_of_rpow_le S hw hp fun y hy ↦ ?_⟩
  exact (H p hp hpP M hM hrot m j hm hhj hj g hg y (hS y hy).1 (z y) (hS y hy).2).2 ξ hξ

end ScalarMultifractal.Oscillation.Mixed
