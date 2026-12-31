module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Weighted.Defs.Observables
public import IntermittentField.Frozen.Defs.structureFn
public import ScalarMultifractal.Levels.OneParent.Regions
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Weighted.Defs.Maximal
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Joining.WindowB.Agree
import IntermittentField.Exponents.Joining.WindowB.Assemble
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Ext.Max.Condition

/-!
# The window tests of the upper bounds

Source: `sections/07-levels.tex:103, 118` (proof of Proposition 7.5, Steps 3 and 4). The window of a cell `U`
of scale `v` has the inner cube `U` and the outer cube `9U`, where the source has `9U` and `81U`; it is tested at every cell near the surface. The test is that the maximal observables of the window, with
the top cutoff `0`, are at most `m^β` times the structure functions. Unlike in the paper the top is `0` and not `l̄`: by the
conditional estimate of *The intermittent field*, (11.17), the test of one surface fails with small probability given
the shells of index larger than `l̄` and the others off a neighbourhood of the surface. So the surfaces of a set `J`
fail together with probability at most `q^{#J}` up to an error `e^{-m²}`.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open IntermittentField ScalarMultifractal.Levels.Surfaces
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

variable {d : ℕ}

/-- The window of the cell `U = 3^v z + □_v`, with the inner cube `U` and the outer cube `9U`. -/
@[expose] noncomputable def boxWindow (v : ℤ) (z : Fin d → ℤ) : Window d where
  rot := 1
  centre := latticePt v z
  scale := v + 2
  centre_mem := ⟨z, by rw [add_sub_cancel_right]; rfl⟩

/-- The surface `Σ_j` fails the window tests: at some cell near `Σ_j` and for some `(a, p, n)` in the list `𝒯`, the maximal
observable with the top `0` for the direction `e_a` and the order `p` at the bottom scale `n` exceeds `Λ p n`. -/
@[expose] def flatFail (M : ABKModel d) (Cδ : ℝ) (c : Vec d) (m : ℕ) (𝒯 : Finset (Fin d × ℝ × ℤ)) (Λ : ℝ → ℤ → ℝ≥0∞)
    (j : ℕ) : Set (ℤ → ShellField d) :=
  {ω | ∃ z ∈ nearCells c m j, ∃ τ ∈ 𝒯, Λ τ.2.1 τ.2.2 <
    flatObservable (sigmaBar M) Cδ M.nu τ.2.2 (Pi.single τ.1 1) τ.2.1 0 (boxWindow (boxScale d m) z) ω}

/-- The flat observable of a window depends on the coefficients in the outer cube only. -/
private theorem flat_congr (M : ABKModel d) (Cδ : ℝ) (n : ℤ) (e' : Vec d) (p : ℝ) (w : Window d) {ω ω' : ℤ → ShellField d}
    (h : ∀ l ≤ (0 : ℤ), Set.EqOn (coeffField M.nu l ω) (coeffField M.nu l ω') w.carrier) :
    flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w ω = flatObservable (sigmaBar M) Cδ M.nu n e' p 0 w ω' :=
  Finset.sup_congr rfl fun l hl ↦ wtMaximal_congr _ _ _ _ _ _ (h l (Finset.mem_Icc.1 hl).2)

/-- **One test, given the others.** If the conditional mean of `S` is at most `c` on an event `G`, and the event `A` does not
change when the environment is replaced by its conditional copy, then `P(A ∩ {Λ < S}) ≤ (c/Λ) P(A) + P(Gᶜ)`. -/
private theorem measure_inter_lt_le (M : ABKModel d) (l : ℤ) (Q : Set (Vec d)) {A G : Set (ℤ → ShellField d)}
    (hA : MeasurableSet A) (hAQ : ∀ᵐ q ∂exjLaw M l Q, q.1 ∈ A → q.2 ∈ A)
    (hG : MeasurableSet[sigmaGT M l ⊔ sigmaLE M l Qᶜ] G) {S : (ℤ → ShellField d) → ℝ≥0∞} (hS : Measurable S) {c a Λ : ℝ≥0∞}
    (hΛ : Λ ≠ 0) (hΛt : Λ ≠ ⊤) (hGa : completedLaw M Gᶜ ≤ a)
    (hc : ∀ᵐ ω ∂completedLaw M, ω ∈ G → condLExp (sigmaGT M l ⊔ sigmaLE M l Qᶜ) (completedLaw M) S ω ≤ c) :
    M.P.toMeasure (A ∩ {ω | Λ < S ω}) ≤ Λ⁻¹ * c * M.P.toMeasure A + a := by
  have hAS : MeasurableSet (A ∩ {ω | Λ < S ω}) := hA.inter (measurableSet_lt measurable_const hS)
  have h := exjwin_assemble M l Q hG (A := Λ⁻¹) (B := 1) (b := 0) (ENNReal.inv_ne_top.2 hΛ) hS
    (Hf := A.indicator 1) (F := (A ∩ {ω | Λ < S ω}).indicator 1) (measurable_one.indicator hA) hc ∅ hGa (by simp) ?_
    (fun ω ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) fun _ ↦ zero_le_one)
  · rwa [lintegral_indicator_one hAS, lintegral_indicator_one hA, add_zero, one_mul, ← mul_assoc] at h
  · filter_upwards [hAQ] with q hq _ _
    refine Set.indicator_apply_le' (fun h1 ↦ ?_) fun _ ↦ zero_le
    rw [Set.indicator_of_mem (hq h1.1), Pi.one_apply, Pi.one_apply, mul_one, mul_comm, ← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hΛ) (Or.inl hΛt)).2 (by rw [one_mul]; exact le_of_lt h1.2)

/-- `x_k ≤ q x_{k-1} + r` and `x_0 ≤ 1` give `x_k ≤ q^k + 2 r` for `q ≤ 1/2`. -/
private theorem le_pow_add {q r : ℝ≥0∞} (hq : q ≤ 1 / 2) {x y : ℝ≥0∞} {k : ℕ} (hx : x ≤ q ^ k + 2 * r)
    (hy : y ≤ q * x + r) : y ≤ q ^ (k + 1) + 2 * r := by
  have h2 : q * (2 * r) ≤ r := by
    calc q * (2 * r) ≤ 1 / 2 * (2 * r) := mul_le_mul' hq le_rfl
      _ = r := by rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  calc y ≤ q * (q ^ k + 2 * r) + r := hy.trans (add_le_add (mul_le_mul' le_rfl hx) le_rfl)
    _ = q ^ (k + 1) + q * (2 * r) + r := by rw [mul_add, pow_succ']
    _ ≤ q ^ (k + 1) + r + r := by gcongr
    _ = _ := by rw [add_assoc, two_mul]

/-- The numbers of the tests of one surface: the depth `g = l̄ - v - j_d - 3` is large, and the union bounds are small. -/
private theorem eventually_numbers (d : ℕ) (hd : 1 ≤ d) (h jd N : ℕ) {csg : ℝ} (hcsg : 0 < csg) (Cpg : ℝ) : ∀ᶠ m : ℕ in atTop,
    (h : ℤ) + 4 ≤ testCutoff d m - boxScale d m - jd - 3 ∧
    (432000 * d * ((m : ℝ) + 1) ^ 7) ^ d * ((m : ℝ) + 1) ^ N * (((m : ℝ) + 1) ^ (-((7 * d + N + 5 : ℕ) : ℝ)) * Cpg) ≤
      ((m : ℝ) + 1) ^ (-4 : ℝ) ∧
    ∀ γ ≤ (1 / 4 : ℝ), (432000 * d * ((m : ℝ) + 1) ^ 7) ^ d * ((m : ℝ) + 1) ^ N * (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) *
      ((testCutoff d m - boxScale d m - jd - 3 : ℤ) : ℝ))))) ≤ Real.exp (-(m : ℝ) ^ 2) := by
  have hx : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun m : ℕ ↦ 6 * Real.logb 3 ((m : ℝ) + 1)) atTop atTop :=
    ((Real.tendsto_logb_atTop (by norm_num)).comp hx).const_mul_atTop (by norm_num)
  set K : ℝ := csg * (3 : ℝ) ^ (-(3 / 2 * ((jd : ℝ) + 3))) with hK
  have hK0 : 0 < K := by positivity
  have hexp : Tendsto (fun x : ℝ ↦ (432000 * d) ^ d * 2 * (x ^ (7 * d + N) * Real.exp (-x))) atTop (𝓝 ((432000 * d) ^ d * 2 * 0)) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero _).const_mul _
  rw [mul_zero] at hexp
  filter_upwards [hlog.eventually_ge_atTop ((h : ℝ) + 7 + jd), hx.eventually_ge_atTop ((432000 * d) ^ d * Cpg),
    hx.eventually_ge_atTop (2 / K), (hexp.comp hx).eventually_le_const one_pos, eventually_ge_atTop 1] with m h1 h2 h3 h4 hm
  have hgap := logb_le_testCutoff_sub_boxScale d m
  set x : ℝ := (m : ℝ) + 1 with hxdef
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hcnt : (432000 * d * x ^ 7) ^ d * x ^ N = (432000 * d) ^ d * x ^ (7 * d + N) := by
    rw [mul_pow, ← pow_mul, pow_add]
    ring
  refine ⟨?_, ?_, fun γ hγ ↦ ?_⟩
  · have h5 := h1.trans hgap
    have : (((h : ℤ) + 7 + jd : ℤ) : ℝ) ≤ ((testCutoff d m - boxScale d m : ℤ) : ℝ) := by push_cast; exact h5
    have := Int.cast_le.1 this
    omega
  · rw [hcnt, Real.rpow_neg hx0.le, Real.rpow_natCast]
    have e : (432000 * d : ℝ) ^ d * x ^ (7 * d + N) * ((x ^ (7 * d + N + 5))⁻¹ * Cpg) = (432000 * d) ^ d * Cpg * (x ^ 5)⁻¹ := by
      rw [pow_add x (7 * d + N) 5]
      field_simp
    rw [e]
    calc _ ≤ x * (x ^ 5)⁻¹ := by gcongr
      _ = _ := by
        rw [Real.rpow_neg hx0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
  · have h6 : K * x ^ 9 ≤ csg * (3 : ℝ) ^ (2 * (1 - γ) * ((testCutoff d m - boxScale d m - jd - 3 : ℤ) : ℝ)) := by
      rw [hK, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hcsg.le
      have e : x ^ 9 = (3 : ℝ) ^ (Real.logb 3 x * 9) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0]
        exact (Real.rpow_natCast x 9).symm
      rw [e, ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have h7 : (0 : ℝ) ≤ testCutoff d m - boxScale d m - jd - 3 := by linarith [h1.trans hgap, Nat.cast_nonneg (α := ℝ) h]
      nlinarith
    have h8 : m ^ 2 + x ≤ K * x ^ 9 := by
      have h9 : 2 ≤ K * x := by rw [div_le_iff₀ hK0] at h3; linarith
      have h10 : x ^ 2 ≤ x ^ 8 := pow_le_pow_right₀ hx1 (by norm_num)
      have h11 : 2 * x ^ 8 ≤ K * x * x ^ 8 := by gcongr
      nlinarith
    rw [hcnt]
    calc _ ≤ (432000 * d : ℝ) ^ d * x ^ (7 * d + N) * (2 * (Real.exp (-x) * Real.exp (-(m : ℝ) ^ 2))) := by
          rw [← Real.exp_add]
          gcongr
          linarith
      _ = (432000 * d) ^ d * 2 * (x ^ (7 * d + N) * Real.exp (-x)) * Real.exp (-(m : ℝ) ^ 2) := by ring
      _ ≤ 1 * Real.exp (-(m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = _ := one_mul _

/-- **The window tests of several surfaces.** For the constant `C_δ` of the data and `γ ≤ γ₀(P₁)`, with `β = 7d + N + 5`: for
a list `𝒯` of at most `(m+1)^N` tests of orders `p ∈ [1, P₁]` in the molecular regime and levels `Λ` larger than
`(m+1)^β` times the structure functions, the surfaces of a finite set `J` all fail the window tests with probability at most
`(m+1)^{-4 #J} + 2 e^{-m²}`. -/
theorem exists_measure_iInter_flatFail_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Cδ : ℝ, 1 ≤ Cδ ∧ ∀ P₁ : ℝ, ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ N : ℕ, ∀ᶠ m : ℕ in atTop,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ (c : Vec d) (𝒯 : Finset (Fin d × ℝ × ℤ))
        (Λ : ℝ → ℤ → ℝ≥0∞), (𝒯.card : ℝ) ≤ ((m : ℝ) + 1) ^ N →
      (∀ τ ∈ 𝒯, 1 ≤ τ.2.1 ∧ τ.2.1 ≤ P₁ ∧ molecularRatio M.nu γ cstar (τ.2.2 + 2) ≤ (blockLength κ γ : ℝ)⁻¹ ∧
        Λ τ.2.1 τ.2.2 ≠ 0 ∧ Λ τ.2.1 τ.2.2 ≠ ⊤ ∧ ∃ hn : τ.2.2 + 2 + (blockLength κ γ).toNat ≤ boxScale d m + 2,
        ENNReal.ofReal (((m : ℝ) + 1) ^ ((7 * d + N + 5 : ℕ) : ℝ)) *
          structureFn M (Pi.single τ.1 1) τ.2.1 (boxScale d m + 2) τ.2.2 (by omega) ≤ Λ τ.2.1 τ.2.2) →
      ∀ J : Finset ℕ, (∀ j ∈ J, j ≤ m) →
        M.P.toMeasure (⋂ j ∈ J, flatFail M Cδ c m 𝒯 Λ j) ≤
          ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) ^ J.card + 2 * ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2)) := by
  classical
  obtain ⟨csg, hcsg, jd, -, Cδ, hCδ, H⟩ := exmax_cond_window_of_one_le d hd hcstar hκ
  refine ⟨Cδ, hCδ, fun P₁ ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H Cδ le_rfl P₁
  refine ⟨γ₀, hγ₀.1, fun γ hγ hle N ↦ ?_⟩
  obtain ⟨Cpg, hCpg, H⟩ := H γ hγ hle
  have hd1 : 1 ≤ d := by omega
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  filter_upwards [eventually_numbers d hd1 (blockLength κ γ).toNat jd N hcsg.1 Cpg, eventually_ge_atTop 1]
    with m ⟨hg, hq, hr⟩ hm M hM hrot c 𝒯 Λ h𝒯 hτ J hJ
  replace hr := hr γ (hle.trans (hγ₀.2.trans (by norm_num)))
  set v := boxScale d m with hv
  set lb := testCutoff d m with hlb
  set g : ℤ := lb - v - jd - 3 with hgdef
  have hlb0 : lb ≤ 0 := by have := testCutoff_add_two_le hd1 m; omega
  have hv3 : (0 : ℝ) < (3 : ℝ) ^ v := by positivity
  have hvl : (3 : ℝ) ^ v ≤ (3 : ℝ) ^ lb := zpow_le_zpow_right₀ (by norm_num) (boxScale_le d m)
  have hx0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let S (z : Fin d → ℤ) (τ : Fin d × ℝ × ℤ) :=
    flatObservable (sigmaBar M) Cδ M.nu τ.2.2 (Pi.single τ.1 1) τ.2.1 0 (boxWindow v z)
  have hSm (z : Fin d → ℤ) (τ : Fin d × ℝ × ℤ) (h : τ ∈ 𝒯) : Measurable (S z τ) := by
    obtain ⟨hp, -, -, -, -, hn, -⟩ := hτ τ h
    exact exjwin_measurable_flat M Cδ _ (boxWindow v z) (by simp only [boxWindow]; omega) (by linarith)
  have hFm (j : ℕ) (hj : j ≤ m) : MeasurableSet (flatFail M Cδ c m 𝒯 Λ j) := by
    obtain ⟨F, hF, -⟩ := exists_finset_nearCells hd1 c hj
    have e : flatFail M Cδ c m 𝒯 Λ j = ⋃ z ∈ F, ⋃ τ ∈ 𝒯, {ω | Λ τ.2.1 τ.2.2 < S z τ ω} := by
      ext ω
      simp only [flatFail, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hF, S, v]
    rw [e]
    exact Finset.measurableSet_biUnion _ fun z _ ↦ Finset.measurableSet_biUnion _ fun τ h ↦
      measurableSet_lt measurable_const (hSm z τ h)
  set q := ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) with hqdef
  set r := ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2)) with hrdef
  have hq2 : q ≤ 1 / 2 := by
    rw [hqdef, show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (2 : ℝ) ≤ (m : ℝ) + 1 := by have : (1 : ℝ) ≤ m := by exact_mod_cast hm
                                          linarith
    calc ((m : ℝ) + 1) ^ (-4 : ℝ) ≤ 2 ^ (-4 : ℝ) := Real.rpow_le_rpow_of_nonpos two_pos h2 (by norm_num)
      _ ≤ 2 ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by rw [Real.rpow_neg_one, one_div]
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero]
    exact prob_le_one.trans le_self_add
  | insert j J hjJ ih =>
    replace ih := ih fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi)
    have hjm := hJ j (Finset.mem_insert_self j J)
    rw [Finset.card_insert_of_notMem hjJ, Finset.set_biInter_insert, Set.inter_comm]
    refine le_pow_add hq2 ih ?_
    set A := ⋂ i ∈ J, flatFail M Cδ c m 𝒯 Λ i with hAdef
    have hA : MeasurableSet A := Finset.measurableSet_biInter _ fun i hi ↦ hFm i (hJ i (Finset.mem_insert_of_mem hi))
    obtain ⟨F, hF, hFc⟩ := exists_finset_nearCells hd1 c hjm
    have hone (z : Fin d → ℤ) (hz : z ∈ F) (τ : Fin d × ℝ × ℤ) (h : τ ∈ 𝒯) :
        M.P.toMeasure (A ∩ {ω | Λ τ.2.1 τ.2.2 < S z τ ω}) ≤
          ENNReal.ofReal (((m : ℝ) + 1) ^ (-((7 * d + N + 5 : ℕ) : ℝ)) * Cpg) * M.P.toMeasure A +
            ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) := by
      obtain ⟨hp, hpP, hmol, hΛ0, hΛt, hn, hΛ⟩ := hτ τ h
      obtain ⟨zs, hzs⟩ := quenched_round (latticePt v z) (v + 2 + g)
      obtain ⟨-, G, hG, hGa, hGc⟩ := H τ.2.1 hp hpP M hM hrot τ.2.2 (v + 2) g (by omega) hg (by omega) hmol
        (Pi.single τ.1 1) (by simp [Book.Ch02.vecNorm]) (boxWindow v z) rfl rfl zs
        fun i ↦ (norm_le_pi_norm (latticePt v z - latticePt (v + 2 + g) zs) i).trans hzs
      refine (measure_inter_lt_le M _ _ hA ?_ hG (hSm z τ h) hΛ0 hΛt hGa hGc).trans (add_le_add (mul_le_mul' ?_ le_rfl) le_rfl)
      · filter_upwards [exjwin_coeff_agree_of_cutoff M (v + 2 + g)
          (cube ((3 : ℝ) ^ (v + 2 + g) • fun i ↦ (zs i : ℝ)) (v + 2 + g + jd))] with ω hag hω
        refine Set.mem_iInter₂.2 fun i hi ↦ ?_
        obtain ⟨z', hz', τ', hτ', hlt⟩ := Set.mem_iInter₂.1 hω i hi
        refine ⟨z', hz', τ', hτ', hlt.trans_eq (flat_congr M Cδ _ _ _ _ fun l _ x hx ↦ hag l x fun hxQ ↦ ?_)⟩
        have hx' : x ∈ rotCube 1 (latticePt v z') (v + 2) := hx
        rw [compare_rotCube_one, Dimension.cube_eq_ball, Metric.mem_ball, dist_eq_norm, zpow_add₀ (by norm_num)] at hx'
        rw [Dimension.cube_eq_ball, Metric.mem_ball, dist_eq_norm] at hxQ
        have hij : i ≠ j := fun e ↦ hjJ (e ▸ hi)
        have h1 : ‖x - latticePt v z‖ ≤ (3 : ℝ) ^ lb := by
          have h2 : (3 : ℝ) ^ (v + 2 + g + jd) ≤ 3 ^ lb := zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h3 : (3 : ℝ) ^ (v + 2 + g) ≤ 3 ^ lb := zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h4 := norm_sub_le_norm_sub_add_norm_sub x (latticePt (v + 2 + g) zs) (latticePt v z)
          rw [norm_sub_rev (latticePt (v + 2 + g) zs)] at h4
          have h5 : ‖x - latticePt (v + 2 + g) zs‖ < (3 : ℝ) ^ (v + 2 + g + jd) / 2 := hxQ
          linarith
        have h6 := le_norm_sub_of_nearCells hd1 hij hz' ((hF z).1 hz) hx'.le h1
        rw [sub_self, norm_zero] at h6
        have h7 : (0 : ℝ) < 3 ^ lb := by positivity
        have h8 := mul_le_mul_of_nonneg_right hd1' h7.le
        norm_num at h6
        linarith
      · rw [ENNReal.ofReal_mul (by positivity)]
        set b : ℝ := ((7 * d + N + 5 : ℕ) : ℝ)
        have h1 : ENNReal.ofReal (((m : ℝ) + 1) ^ (-b)) * ENNReal.ofReal (((m : ℝ) + 1) ^ b) = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
        have h2 := mul_le_mul_right hΛ (ENNReal.ofReal (((m : ℝ) + 1) ^ (-b)))
        rw [← mul_assoc, h1, one_mul] at h2
        calc _ ≤ (Λ τ.2.1 τ.2.2)⁻¹ * (ENNReal.ofReal Cpg * (ENNReal.ofReal (((m : ℝ) + 1) ^ (-b)) * Λ τ.2.1 τ.2.2)) := by gcongr
          _ = (Λ τ.2.1 τ.2.2)⁻¹ * Λ τ.2.1 τ.2.2 * (ENNReal.ofReal (((m : ℝ) + 1) ^ (-b)) * ENNReal.ofReal Cpg) := by ring
          _ = _ := by rw [ENNReal.inv_mul_cancel hΛ0 hΛt, one_mul]
    calc M.P.toMeasure (A ∩ flatFail M Cδ c m 𝒯 Λ j)
        ≤ M.P.toMeasure (⋃ z ∈ F, ⋃ τ ∈ 𝒯, A ∩ {ω | Λ τ.2.1 τ.2.2 < S z τ ω}) := by
          refine measure_mono fun ω ⟨hω, z, hz, τ, h, hlt⟩ ↦ ?_
          exact Set.mem_iUnion₂.2 ⟨z, (hF z).2 hz, Set.mem_iUnion₂.2 ⟨τ, h, hω, hlt⟩⟩
      _ ≤ ∑ z ∈ F, ∑ τ ∈ 𝒯, M.P.toMeasure (A ∩ {ω | Λ τ.2.1 τ.2.2 < S z τ ω}) :=
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z _ ↦ measure_biUnion_finset_le _ _)
      _ ≤ ∑ z ∈ F, ∑ τ ∈ 𝒯, (ENNReal.ofReal (((m : ℝ) + 1) ^ (-((7 * d + N + 5 : ℕ) : ℝ)) * Cpg) * M.P.toMeasure A +
            ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ)))))) :=
          Finset.sum_le_sum fun z hz ↦ Finset.sum_le_sum fun τ h ↦ hone z hz τ h
      _ = ENNReal.ofReal (F.card * 𝒯.card * (((m : ℝ) + 1) ^ (-((7 * d + N + 5 : ℕ) : ℝ)) * Cpg)) * M.P.toMeasure A +
            ENNReal.ofReal (F.card * 𝒯.card * (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ)))))) := by
          rw [Finset.sum_const, Finset.sum_const, smul_smul, nsmul_eq_mul, Nat.cast_mul,
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ F.card * 𝒯.card),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ F.card * 𝒯.card), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          ring
      _ ≤ q * M.P.toMeasure A + r := by
          refine add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_trans ?_ hq)) le_rfl)
            (ENNReal.ofReal_le_ofReal (le_trans ?_ hr)) <;> gcongr

end ScalarMultifractal.Levels.OneParent
