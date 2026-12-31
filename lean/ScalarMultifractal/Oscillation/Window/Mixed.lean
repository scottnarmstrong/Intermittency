module

public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Weighted.Defs.Window
public import IntermittentField.Frozen.Defs.structureFn
public import ScalarMultifractal.Oscillation.Window.Bound
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Joining.Chain.Event
import IntermittentField.Exponents.Joining.WindowB.Agree
import IntermittentField.Exponents.Joining.WindowB.Assemble
import IntermittentField.Exponents.Joining.WindowB.Meas
import ScalarMultifractal.Oscillation.Window.Arith
import ScalarMultifractal.Oscillation.Window.Copy
import ScalarMultifractal.Oscillation.Window.Geometry

/-!
# The mixed estimate at positive viscosity

`sections/06-pressure.tex:115-119` (proof of Proposition 6.5(a), Step 2, up to "We let `ν ↓ 0`"), `A = 8`. For a cell
`I` of scale `-m`, `j ≤ 8m`, `n = -m - j`, its window `w` of scale `l = 2 - m`, and `1 ≤ p ≤ P ≤ t`, `E[L_j(I)^p] ≤ C
(m+3)^{(30+d+γ)p} 3^{djp/t} 𝒮^ν_t(l; n)^{p/t} E[M(U_*; u^ν)^p] + (C 3^{-2m})^p`.

Both theorems are **intermediate lemmas**: the conditional estimate *The intermittent field* (11.17) at the order `t`
is not proved here. It enters as data of the one window, order and model at hand (for each coordinate `e_a` an event
`G ∈ 𝒢`, the bound of its complement and the bound of `E[S^♭_{w,a}(t; n) | 𝒢]` on it, as in the conclusion of *The
intermittent field*'s `exmax_cond`). The molecular condition at `n`, `h ≤ j` and `t ≤ p_*` are only needed to supply
it.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Window

/-- The events and the conditional bounds of the coordinates `e_a` are combined, and the conditional Jensen inequality
is applied with the power `q ≤ 1`: on one event `G ∈ 𝒢`, `E[(∑_a S_a)^q | 𝒢] ≤ (d c)^q`. -/
private theorem exists_common_event {d : ℕ} (M : ABKModel d) (l : ℤ) (Q : Set (Vec d))
    {S : Fin d → (ℤ → ShellField d) → ℝ≥0∞} (hS : ∀ a, Measurable (S a)) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {b c : ℝ≥0∞}
    (H : ∀ a, ∃ G : Set (ℤ → ShellField d), MeasurableSet[sigmaGT M l ⊔ sigmaLE M l Qᶜ] G ∧ completedLaw M Gᶜ ≤ b ∧
      ∀ᵐ ω ∂completedLaw M, ω ∈ G → condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) (S a) ω ≤ c) :
    ∃ G : Set (ℤ → ShellField d), MeasurableSet[sigmaGT M l ⊔ sigmaLE M l Qᶜ] G ∧ completedLaw M Gᶜ ≤ d * b ∧
      ∀ᵐ ω ∂completedLaw M, ω ∈ G →
        condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) (fun η ↦ (∑ a, S a η) ^ q) ω ≤ (d * c) ^ q := by
  choose G hG hGb hGc using H
  refine ⟨⋂ a, G a, MeasurableSet.iInter hG, ?_, ?_⟩
  · rw [Set.compl_iInter]
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ hGb a).trans_eq ?_)
    simp
  · refine condLExp_rpow_le_of_le M l Q (κ := fun _ ↦ d * c) (Finset.measurable_fun_sum _ fun a _ ↦ hS a) hq hq1 ?_
    have hsum := condLExp_finsetSum (P := completedLaw M) (sigmaGT M l ⊔ sigmaLE M l Qᶜ) Finset.univ
      fun a ↦ ((hS a).mono (pi_le_completedSigma M) le_rfl).aemeasurable
    have e : (∑ a, S a) = fun η ↦ ∑ a, S a η := funext fun η ↦ Finset.sum_apply _ _ _
    rw [e] at hsum
    filter_upwards [hsum, ae_all_iff.2 hGc] with ω h1 h2 hω
    rw [h1, Finset.sum_apply]
    refine (Finset.sum_le_sum fun a _ ↦ h2 a (Set.mem_iInter.1 hω a)).trans_eq ?_
    simp

/-- **The mixed estimate at `ν > 0` for one window** (an intermediate lemma: the conditional estimate (11.17) at the order
`t` is the hypothesis on the coordinates `a`). `I = 3^{-m} y + □_{-m}`, `W = 9 I ⊆ Q_* = x₀ + □_{l+g+j_d}`,
`U_* = x₀ + □_{l+g+j_d+4} ⊆ D`, `l = 2 - m`, `g = h + ⌈2 log₃(9m+10)⌉`, `n = -m-j`, and `𝒢` is the completed σ-algebra of the
shells of scale `> l + g` and of the others off `Q_*`. The constant depends on `d`, `c_*`, `j_d`, then on `γ`, `P`, `t`, `h`,
`c_sg` and `C_{t,γ}`; not on `p`, the law, `ν`, the cell or `m`, `j`. -/
theorem exists_mixed_of_cond (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (jd : ℕ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ P t : ℝ, 1 ≤ P → P ≤ t → ∀ (h : ℕ) (csg Cpg : ℝ), 0 < csg → 0 < Cpg →
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 1 ≤ p → p ≤ P →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m j : ℕ, 2 ≤ m → j ≤ 8 * m → ∀ g : ℤ, g = h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉ →
    ∀ (y : Fin d → ℤ) (x₀ : Vec d), 2 - (m : ℤ) + g + jd + 4 ≤ 0 →
    (cellWindow m y).carrier ⊆ cube x₀ (2 - (m : ℤ) + g + jd) → cube x₀ (2 - (m : ℤ) + g + jd + 4) ⊆ cube 0 0 →
    ∀ (Cδ : ℝ) (e' : Vec d),
    (∀ a : Fin d, ∃ G : Set (ℤ → ShellField d),
      MeasurableSet[sigmaGT M (2 - (m : ℤ) + g) ⊔ sigmaLE M (2 - (m : ℤ) + g) (cube x₀ (2 - (m : ℤ) + g + jd))ᶜ] G ∧
      completedLaw M Gᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
      ∀ᵐ ω ∂completedLaw M, ω ∈ G →
        condLExp (sigmaGT M (2 - (m : ℤ) + g) ⊔ sigmaLE M (2 - (m : ℤ) + g) (cube x₀ (2 - (m : ℤ) + g + jd))ᶜ) (completedLaw M)
          (flatObservable (sigmaBar M) Cδ M.nu (-((m : ℤ) + j)) (Pi.single a 1) t 0 (cellWindow m y)) ω ≤
          ENNReal.ofReal Cpg * structureFn M e' t (2 - m) (-((m : ℤ) + j)) (by omega)) →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∫⁻ ω, cellMax y (-(m : ℤ)) (-((m : ℤ) + j))
        (fun c ↦ cubeAverage M.nu_pos 0 0 ω (cube c (-((m : ℤ) + j))) ξ) ^ p ∂M.P.toMeasure ≤
      ENNReal.ofReal (C * ((m : ℝ) + 3) ^ ((30 + (d + γ)) * p) * (3 : ℝ) ^ ((d : ℝ) * j * p / t)) *
        structureFn M e' t (2 - m) (-((m : ℤ) + j)) (by omega) ^ (p / t) *
        ∫⁻ ω, ENNReal.ofReal (cubeOscillation (cube x₀ (2 - (m : ℤ) + g + jd + 4)) (2 - (m : ℤ) + g + jd + 4)
          (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
            (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p ∂M.P.toMeasure +
      ENNReal.ofReal ((C * (3 : ℝ) ^ (-(2 * (m : ℝ)))) ^ p) := by
  obtain ⟨Cdet, γdet, hCdet, hγdet, Hpw⟩ := exists_cellMax_rpow_le_chain d hd cstar hcstar jd
  obtain ⟨γE, hγE, Hev⟩ := exjchain_event d hd hcstar.1
  refine ⟨min γdet (min γE (1 / 4)), lt_min hγdet (lt_min hγE (by norm_num)),
    fun γ hγ hle P t hP hPt h csg Cpg hcsg hCpg ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle1, hle2, hle4⟩ := hle
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith only [Real.exp_one_lt_d9]
  obtain ⟨Cev, hCev, Hev⟩ := Hev ((2 * P + 1) * Real.log 3) (one_le_mul_of_one_le_of_one_le (by linarith) hlog3)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  set K : ℝ := (d : ℝ) * (1 + 2 * d) with hK
  have hK0 : 0 < K := by positivity
  set C₁ : ℝ := (d : ℝ) ^ P * max 1 (Cdet * Cev ^ 5 * 9 ^ 30 * ((3 : ℝ) ^ (((h : ℝ) + 1) * ((d + γ) / 2)) *
    9 ^ (d + γ))) ^ P * max 1 (d * Cpg) with hC₁
  set C₂ : ℝ := K * max 1 (d * (2 * Real.exp (2 * P * Real.log 3 * (1 + 2 * P * Real.log 3 / csg)) + 3 * Cev))
    with hC₂
  have hC₂0 : 0 < C₂ := mul_pos hK0 (lt_max_of_lt_left one_pos)
  refine ⟨max C₁ C₂, lt_max_of_lt_right hC₂0, ?_⟩
  intro p hp1 hpP M hM hrot m j hm hj g hg y x₀ hs hW hU Cδ e' hcond ξ hξ
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith
  have hq : 0 < p / t := by positivity
  have hq1 : p / t ≤ 1 := (div_le_one ht0).2 (hpP.trans hPt)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact add_nonneg (by positivity) (Int.ceil_nonneg (mul_nonneg zero_le_two
      (Real.logb_nonneg (by norm_num) (by linarith only [hm0]))))
  have hflat : ∀ a : Fin d, Measurable (flatObservable (sigmaBar M) Cδ M.nu (-((m : ℤ) + j)) (Pi.single a 1) t 0
      (cellWindow m y)) := fun a ↦
    exjwin_measurable_flat M Cδ _ (cellWindow m y) (by simp only [cellWindow]; omega) ht0.le
  obtain ⟨G, hG, hGb, hGc⟩ := exists_common_event M _ _ hflat hq hq1 hcond
  have hE := Hev γ M hM hrot hle2 (exjLaw M (2 - (m : ℤ) + g) (cube x₀ (2 - (m : ℤ) + g + jd))) Prod.fst Prod.snd
    measurable_fst.aemeasurable measurable_snd.aemeasurable (exjLaw_map_fst M _ _) (exjLaw_map_snd M _ _)
    (2 - m) (2 - (m : ℤ) + g + jd) (latticePt (-(m : ℤ)) y) x₀ (by omega) hs (9 * (m : ℝ) + 10) (by linarith only [hm0])
  have hyD : cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ⊆ cube 0 0 := by
    refine (TwoLevel.chainA_cube_subset _ (show -(m : ℤ) ≤ 2 - m by omega)).trans ((cellWindow_carrier m y).symm.subset.trans
      (hW.trans ((TwoLevel.chainA_cube_subset x₀ (by omega)).trans hU)))
  refine (exjwin_assemble M _ _ hG
    (A := ENNReal.ofReal ((d : ℝ) ^ p * (3 : ℝ) ^ ((d : ℝ) * j * p / t)) *
      ENNReal.ofReal (Cdet * (Cev * (1 + (9 * (m : ℝ) + 10)) ^ 6) ^ 5 * (3 : ℝ) ^ (((d : ℝ) + γ) * g / 2)) ^ p)
    (B := ENNReal.ofReal ((K * 3 ^ (m + j)) ^ p))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top))
    ((Finset.measurable_fun_sum _ fun a _ ↦ hflat a).pow_const _)
    (exjwin_measurable_osc M x₀ (2 - (m : ℤ) + g + jd + 4) ξ p hU) hGc _ hGb hE ?_ fun ω ↦ ?_).trans
    (add_le_add ?_ ?_)
  · filter_upwards [exjwin_coeff_agree M (2 - (m : ℤ) + g) (cube x₀ (2 - (m : ℤ) + g + jd))] with q hag _ hqE
    simp only [not_or, not_lt] at hqE
    exact Hpw γ hγ hle1 M hM hrot Cδ _ hm j hp0 (hP.trans hPt) y x₀ g hg0 hW hU q.1 q.2 hag ξ hqE.1 hqE.2.1 hqE.2.2
  · rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
    exact ENNReal.rpow_le_rpow (cellMax_le_face M.nu_pos m j hyD hξ ω) hp0.le
  · have hmain := mixed_main_le (κ := d * Cpg) (e := d + γ) hd1 hCdet.le hCev.le (by positivity) (by positivity) hp0.le hpP
      hq.le hq1 h m hg
    set SF := structureFn M e' t (2 - m) (-((m : ℤ) + j)) (by omega)
    have e1 : (d : ℝ≥0∞) * (ENNReal.ofReal Cpg * SF) = ENNReal.ofReal (d * Cpg) * SF := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast, mul_assoc]
    rw [e1, ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
    refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hmain
      (show 0 ≤ (3 : ℝ) ^ ((d : ℝ) * j * p / t) by positivity)).trans ?_)
    gcongr
    exact le_max_left _ _
  · have htail := mixed_tail_le hcsg hle4 hK0.le hCev.le hd1 hp1 hpP hj hg
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (htail.trans (Real.rpow_le_rpow (by positivity) ?_ hp0.le))
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **The mixed estimate at `ν > 0` for the cells which meet a compact `K ⊆ D`** (an intermediate lemma, as
`exists_mixed_of_cond`): the constant `C` depends on the data and `γ` (and `P`, `t`, `h`, `c_sg`, `C_{t,γ}`), the threshold
`m₁` also on `K`. For `m ≥ m₁`, a cell `I` of scale `-m` which meets `K` and any lattice point `z_* = 3^{l_*} z` nearest to its
centre, `U_* ⊆ D`, and the conditional estimate of the window `9 I` at the order `t` implies the mixed estimate. The other
properties of `U_*` are in `exists_window_geometry`. -/
theorem exists_mixed_near_of_cond (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {jd : ℕ} (hjd : 1 ≤ jd) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ P t : ℝ, 1 ≤ P → P ≤ t → ∀ (h : ℕ) (csg Cpg : ℝ), 0 < csg → 0 < Cpg →
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 → ∃ m₁ : ℕ, ∀ p : ℝ, 1 ≤ p → p ≤ P →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m j : ℕ, m₁ ≤ m → j ≤ 8 * m → ∀ g : ℤ, g = h + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉ →
    ∀ y : Fin d → ℤ, (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ∩ K).Nonempty →
    ∀ z : Fin d → ℤ, (∀ i, |latticePt (-(m : ℤ)) y i - (3 : ℝ) ^ (2 - (m : ℤ) + g) * z i| ≤
      (3 : ℝ) ^ (2 - (m : ℤ) + g) / 2) →
    let Qs := cube (latticePt (2 - (m : ℤ) + g) z) (2 - (m : ℤ) + g + jd)
    let Us := cube (latticePt (2 - (m : ℤ) + g) z) (2 - (m : ℤ) + g + jd + 4)
    Us ⊆ cube 0 0 ∧ ∀ (Cδ : ℝ) (e' : Vec d),
    (∀ a : Fin d, ∃ G : Set (ℤ → ShellField d),
      MeasurableSet[sigmaGT M (2 - (m : ℤ) + g) ⊔ sigmaLE M (2 - (m : ℤ) + g) Qsᶜ] G ∧
      completedLaw M Gᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
      ∀ᵐ ω ∂completedLaw M, ω ∈ G →
        condLExp (sigmaGT M (2 - (m : ℤ) + g) ⊔ sigmaLE M (2 - (m : ℤ) + g) Qsᶜ) (completedLaw M)
          (flatObservable (sigmaBar M) Cδ M.nu (-((m : ℤ) + j)) (Pi.single a 1) t 0 (cellWindow m y)) ω ≤
          ENNReal.ofReal Cpg * structureFn M e' t (2 - m) (-((m : ℤ) + j)) (by omega)) →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∫⁻ ω, cellMax y (-(m : ℤ)) (-((m : ℤ) + j))
        (fun c ↦ cubeAverage M.nu_pos 0 0 ω (cube c (-((m : ℤ) + j))) ξ) ^ p ∂M.P.toMeasure ≤
      ENNReal.ofReal (C * ((m : ℝ) + 3) ^ ((30 + (d + γ)) * p) * (3 : ℝ) ^ ((d : ℝ) * j * p / t)) *
        structureFn M e' t (2 - m) (-((m : ℤ) + j)) (by omega) ^ (p / t) *
        ∫⁻ ω, ENNReal.ofReal (cubeOscillation Us (2 - (m : ℤ) + g + jd + 4)
          (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
            (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p ∂M.P.toMeasure +
      ENNReal.ofReal ((C * (3 : ℝ) ^ (-(2 * (m : ℝ)))) ^ p) := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_mixed_of_cond d hd cstar hcstar jd
  refine ⟨γ₀, hγ₀, fun γ hγ hle P t hP hPt h csg Cpg hcsg hCpg ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H γ hγ hle P t hP hPt h csg Cpg hcsg hCpg
  refine ⟨C, hC, fun K hK hKD ↦ ?_⟩
  obtain ⟨δ, hδ, hδD⟩ := hK.exists_cthickening_subset_open (cube_isDomain 0 0).1 hKD
  obtain ⟨m₁, hm₁, HG⟩ := exists_window_geometry hδ hδD h hjd
  refine ⟨m₁, fun p hp hpP M hM hrot m j hm hj g hg y hy z hz ↦ ?_⟩
  obtain ⟨-, hs, -, hW, -, -, hU⟩ := HG m hm g hg y hy z hz
  exact ⟨hU, fun Cδ e' ↦ H p hp hpP M hM hrot m j (hm₁.trans hm) hj g hg y _ hs hW hU Cδ e'⟩

end ScalarMultifractal.Oscillation.Window
