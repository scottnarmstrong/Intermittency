module

public import AnomalousScaling.Interfaces.TwoLevelChain
public import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
public import AnomalousScaling.TwoLevel.WindowAB.Majorant
import AnomalousScaling.TwoLevel.WindowCD.Energy

/-!
# The variable bounding the energy at the cutoff

AZ (09:294-299): the variable `Y⁰₁` of part (c) of `l.two.window`, built from the box variable of
part (b), the error of the domain, and the event that the errors of the lattice cubes are large.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Interfaces
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The maximum over the lattice cubes of scale `k` of the errors at the order `1/32`. -/
@[expose] noncomputable def twoCDGridMax (M : ABKModel d) (z : Vec d) (c' m k : ℤ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ⨆ j : cellIndex d (c' - 2) m, ENNReal.ofReal
    (cubeError M (1 / 32) (z + (3 : ℝ) ^ (c' - 2) • (fun a ↦ (j.1 a : ℝ))) k m ω)

/-- The variable `Y⁰₁` of (09:297), with the exceptional event read on the rescaled sum. -/
@[expose] noncomputable def twoCDGradient (M : ABKModel d) (z : Vec d) (c' m : ℤ)
    (Yb : (ℤ → ShellField d) → ℝ≥0∞) (β t Ecap : ℝ) (h : ℕ) (Cc : ℝ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  let E := fun ω ↦ ENNReal.ofReal (cubeError M (1 / 16) z m m ω)
  ENNReal.ofReal Cc * (1 + Yb ω + E ω +
    {ω | ENNReal.ofReal (t * β) <
        ∑ k ∈ Finset.Icc c' m, ENNReal.ofReal β * twoCDGridMax M z c' m k ω}.indicator
      (fun ω ↦ ENNReal.ofReal (Real.exp (Ecap * h)) * (1 + 2 * E ω)) ω)

theorem twoCD_measurable_gradient [NeZero d] (M : ABKModel d) (z : Vec d) (c' m : ℤ)
    {Yb : (ℤ → ShellField d) → ℝ≥0∞} (hYb : AEMeasurable Yb M.P.toMeasure)
    (β t Ecap : ℝ) (h : ℕ) (Cc : ℝ) :
    AEMeasurable (twoCDGradient M z c' m Yb β t Ecap h Cc) M.P.toMeasure := by
  have hE : Measurable fun ω ↦ ENNReal.ofReal (cubeError M (1 / 16) z m m ω) :=
    (two_window_cubeError_measurable M (by norm_num) z m m le_rfl).ennreal_ofReal
  have hS : Measurable fun ω ↦
      ∑ k ∈ Finset.Icc c' m, ENNReal.ofReal β * twoCDGridMax M z c' m k ω :=
    Finset.measurable_sum _ fun k hk ↦ measurable_const.mul
      (Measurable.iSup fun j ↦ (two_window_cubeError_measurable M (by norm_num) _ k m
        (Finset.mem_Icc.1 hk).2).ennreal_ofReal)
  have h12 := (measurable_const (a := (1 : ℝ≥0∞))).add
    ((measurable_const (a := (2 : ℝ≥0∞))).mul hE)
  have hT := ((measurable_const (a := ENNReal.ofReal (Real.exp (Ecap * h)))).mul h12).indicator
    (measurableSet_lt (measurable_const (a := ENNReal.ofReal (t * β))) hS)
  exact (((aemeasurable_const.add hYb).add hE.aemeasurable).add hT.aemeasurable).const_mul _

/-- AZ Lemma 9.5(c) with the variable `Y⁰₁`. -/
theorem exists_twoCD_gradient (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ γ₁ t Cc : ℝ, 0 < γ₁ ∧ 0 < t ∧ 0 < Cc ∧
      ∀ M : ABKModel d, M.gamma ≤ γ₁ → IsShellModel M M.gamma cstar →
      ∀ (ω : ℤ → ShellField d) (z : Vec d) (m c c' : ℤ) (Nstar h : ℕ) (β : ℝ),
      c ≤ c' → c' < m → m - c' ≤ (Nstar : ℤ) * h → M.gamma * ((m : ℝ) - c) ≤ 1 → 0 < β →
      ∀ e : Vec d, vecNorm e = 1 → ∀ u : H1Function (cube z m),
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z m) u 0 →
      (∃ w : H10Function (cube z m), w.toH1Function.toFun =ᵐ[volume.restrict (cube z m)]
        fun y ↦ u.toFun y - vecDot e y) →
      ∀ Yb : (ℤ → ShellField d) → ℝ≥0∞,
      (∀ (B : Set (Vec d)) (i : ℤ), IsBox B i → B ⊆ cube z m → c' - 1 ≤ i →
        ENNReal.ofReal (cubeOscillation B i fun y ↦ u.toFun y - vecDot e y) ≤ Yb ω) →
      ∀ n : cellIndex d (c' - 2) m,
      let x := z + (3 : ℝ) ^ (c' - 2) • fun a ↦ (n.1 a : ℝ)
      ∀ l, c' < l →
        ENNReal.ofReal ((sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
          normalizedL2On (cube x l ∩ cube z m) fun y ↦ vecNorm (u.grad y)) ≤
          twoCDGradient M z c' m Yb β t ((d : ℝ) * Nstar) h Cc ω := by
  obtain ⟨γc, t, Cc, hγc, ht, hCc, Hc⟩ := exists_two_window_energy d hd hcstar
  refine ⟨γc, t, Cc, hγc.1, ht.1, hCc, ?_⟩
  intro M hγ hM ω z m c c' Nstar h β hcc hcm hspan hγspan hβ e he u hu hbc Yb Hbox n x l hl
  have hx : x ∈ cube z m := two_window_grid_centre_mem_iff.2 n.2
  by_cases hYtop : Yb ω = ⊤
  · have : twoCDGradient M z c' m Yb β t ((d : ℝ) * Nstar) h Cc ω = ⊤ := by
      simp only [twoCDGradient, hYtop, add_top, top_add]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.2 hCc).ne'
    rw [this]
    exact le_top
  have hosc : l ≤ m - 4 → cubeOscillation (cube x (l + 3) ∩ cube z m) (l + 3)
      (fun y ↦ u.toFun y - vecDot e y) ≤ (Yb ω).toReal := by
    intro hlm
    have hbox : IsBox (cube x (l + 3) ∩ cube z m) (l + 3) := by
      simpa only [min_eq_left (show l + 3 ≤ m by omega)] using isBox_cube_inter hx (l + 3)
    exact (ENNReal.ofReal_le_iff_le_toReal hYtop).1
      (Hbox _ _ hbox Set.inter_subset_right (by omega))
  have H := Hc M.gamma hγ M hM ω z x m c c' l hx hcc hcm hl hγspan e he u hu hbc
    (Yb ω).toReal ENNReal.toReal_nonneg hosc
  refine (ENNReal.ofReal_le_ofReal H).trans ?_
  have hE0 : 0 ≤ cubeError M (1 / 16) z m m ω := by
    rw [two_window_cubeError_self]
    exact homogErrorS_nonneg (by norm_num) ..
  have hmain : ENNReal.ofReal (Cc * (1 + (Yb ω).toReal + cubeError M (1 / 16) z m m ω)) =
      ENNReal.ofReal Cc * (1 + Yb ω + ENNReal.ofReal (cubeError M (1 / 16) z m m ω)) := by
    rw [ENNReal.ofReal_mul hCc.le,
      ENNReal.ofReal_add (add_nonneg zero_le_one ENNReal.toReal_nonneg) hE0,
      ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hYtop]
  refine ENNReal.ofReal_add_le.trans ?_
  rw [hmain]
  unfold twoCDGradient
  dsimp only
  rw [mul_add (ENNReal.ofReal Cc)
    (1 + Yb ω + ENNReal.ofReal (cubeError M (1 / 16) z m m ω))]
  refine add_le_add le_rfl ?_
  split_ifs with hgood
  · rw [ENNReal.ofReal_zero]
    exact zero_le
  have hbad : ω ∈ {ω | ENNReal.ofReal (t * β) <
      ∑ k ∈ Finset.Icc c' m, ENNReal.ofReal β * twoCDGridMax M z c' m k ω} := by
    push Not at hgood
    obtain ⟨k, hk, hbig⟩ := hgood
    have hle : ENNReal.ofReal (cubeError M (1 / 32) x k m ω) ≤ twoCDGridMax M z c' m k ω :=
      le_iSup_of_le n le_rfl
    change ENNReal.ofReal (t * β) < _
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun k ↦ ENNReal.ofReal β * twoCDGridMax M z c' m k ω) (fun _ _ ↦ zero_le) hk)
    refine lt_of_lt_of_le ?_ (mul_le_mul' le_rfl hle)
    rw [← ENNReal.ofReal_mul hβ.le, mul_comm t]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hβ (ht.1.trans hbig))).2
      (mul_lt_mul_of_pos_left hbig hβ)
  rw [Set.indicator_of_mem hbad, ENNReal.ofReal_mul (mul_nonneg hCc.le (Real.exp_nonneg _)),
    ENNReal.ofReal_mul hCc.le, ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two hE0),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, mul_assoc]
  refine mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 ?_)) le_rfl)
  have h1 : (m : ℝ) - c' ≤ (Nstar : ℝ) * h := by exact_mod_cast hspan
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

end AnomalousScaling.TwoLevel
