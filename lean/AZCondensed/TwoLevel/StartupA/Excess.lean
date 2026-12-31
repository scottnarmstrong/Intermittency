module

public import AZCondensed.TwoLevel.StartupA.Affine
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.normalizedSize
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.TwoLevel.StartupA.Solution
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddCompose
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Summing the affine excesses over finer scales -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal BigOperators

namespace AZCondensed.Startup

private theorem startup_geom_le_two : (1 - 1 / 9 : ℝ≥0∞)⁻¹ ≤ 2 := by
  have hr : ENNReal.ofReal (1 / 9 : ℝ) = (1 / 9 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [← hr, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub (1 : ℝ) (by norm_num : (0 : ℝ) ≤ 1 / 9),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < 1 - (1 / 9 : ℝ))]
  simpa only [ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal (by norm_num : (1 - (1 / 9 : ℝ))⁻¹ ≤ 2)

private theorem startup_weighted_geometric_sum (F : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑ l ∈ Finset.range k, F l * (1 / 9 : ℝ≥0∞) ^ (k - l)) ≤
      2 * ∑' l : ℕ, F l := by
  let f (a : ℕ × ℕ) := F a.1 * (1 / 9 : ℝ≥0∞) ^ a.2
  let e (a : Σ k : ℕ, Fin k) : ℕ × ℕ := (a.2.val, a.1 - a.2.val)
  have he : Function.Injective e := by
    rintro ⟨k, l⟩ ⟨k', l'⟩ h
    have hl := congrArg Prod.fst h
    have hk := congrArg Prod.snd h
    change l.val = l'.val at hl
    change k - l.val = k' - l'.val at hk
    have heq : k = k' := by omega
    subst k'
    congr
    exact Fin.ext hl
  calc
    _ = ∑' a : Σ k : ℕ, Fin k, f (e a) := by
      rw [ENNReal.tsum_sigma']
      congr 1
      funext k
      rw [tsum_fintype]
      change _ = ∑ b : Fin k, F b.val * (1 / 9 : ℝ≥0∞) ^ (k - b.val)
      exact (Fin.sum_univ_eq_sum_range _ _).symm
    _ ≤ ∑' a, f a := ENNReal.tsum_comp_le_tsum_of_injective he f
    _ ≤ _ := by
      rw [ENNReal.tsum_prod']
      change (∑' u : ℕ, ∑' v : ℕ, F u * (1 / 9 : ℝ≥0∞) ^ v) ≤ _
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      rw [ENNReal.tsum_mul_right, mul_comm (2 : ℝ≥0∞)]
      exact mul_le_mul_right startup_geom_le_two _

private theorem startup_scaled_recurrence_sum (n : ℤ) {C : ℝ} (hC : 0 ≤ C)
    (E B : ℤ → ℝ) (hE : 0 ≤ E n) (hB : ∀ i, 0 ≤ B i)
    (hrec : ∀ i ≤ n, E i ≤ C * 3 ^ (-(n - i)) * E n +
      C * ∑ j ∈ Finset.Ioc i n, (3 : ℝ) ^ (-(j - i)) * B j) :
    (∑' k : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (n - (k : ℤ)) * E (n - (k : ℤ)))) ≤
      ENNReal.ofReal (2 * C * (3 : ℝ) ^ n * E n) +
      ENNReal.ofReal (2 * C) *
        ∑' k : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (n - (k : ℤ)) * B (n - (k : ℤ))) := by
  let i (k : ℕ) := n - (k : ℤ)
  let r : ℝ≥0∞ := 1 / 9
  let F (k : ℕ) := ENNReal.ofReal ((3 : ℝ) ^ i k * B (i k))
  let A := ENNReal.ofReal (C * (3 : ℝ) ^ n * E n)
  have kernel (k l : ℕ) (hl : l ≤ k) :
      (3 : ℝ) ^ i k * (3 : ℝ) ^ (-(i l - i k)) =
        (3 : ℝ) ^ i l * (1 / 9 : ℝ) ^ (k - l) := by
    have hpow : (3 : ℝ) ^ (-(2 : ℤ) * ((k - l : ℕ) : ℤ)) = (1 / 9 : ℝ) ^ (k - l) := by
      rw [zpow_mul, zpow_natCast]
      norm_num
    rw [← hpow, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    dsimp [i]
    omega
  have hrpow (k : ℕ) : ENNReal.ofReal ((1 / 9 : ℝ) ^ k) = r ^ k := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [r]
  have term (k : ℕ) :
      ENNReal.ofReal ((3 : ℝ) ^ i k * E (i k)) ≤
        A * r ^ k + ENNReal.ofReal C * ∑ l ∈ Finset.range k, F l * r ^ (k - l) := by
    have hk : i k ≤ n := by dsimp [i]; omega
    have he : (Finset.range k).image i = Finset.Ioc (i k) n := by
      ext j
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc, i]
      constructor
      · rintro ⟨l, hl, rfl⟩
        omega
      · intro hj
        exact ⟨(n - j).toNat, by omega, by omega⟩
    have hinj : Function.Injective i := by
      intro j l h
      dsimp [i] at h
      omega
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hrec (i k) hk)
      (by positivity))).trans_eq ?_
    have hfirst : (3 : ℝ) ^ i k * (C * (3 : ℝ) ^ (-(n - i k)) * E n) =
        (C * (3 : ℝ) ^ n * E n) * (1 / 9 : ℝ) ^ k := by
      have hzero : i 0 = n := by simp [i]
      calc
        _ = C * E n * ((3 : ℝ) ^ i k * (3 : ℝ) ^ (-(i 0 - i k))) := by rw [hzero]; ring
        _ = _ := by rw [kernel k 0 (Nat.zero_le k), hzero, Nat.sub_zero]; ring
    have hpos (j : ℤ) : 0 ≤ (3 : ℝ) ^ (-(j - i k)) * B j :=
      mul_nonneg (by positivity) (hB j)
    rw [mul_add, ENNReal.ofReal_add (by positivity)
      (mul_nonneg (by positivity) (mul_nonneg hC (Finset.sum_nonneg fun j _ ↦ hpos j))), hfirst,
      ENNReal.ofReal_mul (by positivity), hrpow, ← he, Finset.sum_image hinj.injOn, ← mul_assoc,
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun l _ ↦
        mul_nonneg (by positivity) (hpos (i l))), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [show (3 : ℝ) ^ i k * C * ((3 : ℝ) ^ (-(i l - i k)) * B (i l)) =
        C * (((3 : ℝ) ^ i k * (3 : ℝ) ^ (-(i l - i k))) * B (i l)) by ring,
      kernel k l (Finset.mem_range.1 hl).le,
      show (3 : ℝ) ^ i l * (1 / 9 : ℝ) ^ (k - l) * B (i l) =
        ((3 : ℝ) ^ i l * B (i l)) * (1 / 9 : ℝ) ^ (k - l) by ring,
      ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (mul_nonneg (by positivity) (hB _)), hrpow]
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ENNReal.tsum_geometric]
  refine add_le_add ?_ (mul_le_mul_right (startup_weighted_geometric_sum F) _ |>.trans_eq ?_)
  · rw [show 2 * C * (3 : ℝ) ^ n * E n = (C * (3 : ℝ) ^ n * E n) * 2 by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right startup_geom_le_two A
  · rw [← mul_assoc, mul_comm (ENNReal.ofReal C) 2, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Equation (7.41). The length-weighted excess is bounded by the initial oscillation and the
length-weighted sum of the coefficient errors times the solution oscillations. -/
theorem startup_excess_sum_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_app_scalar :
      ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ m : ℤ,
        |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
          sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
        C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
        (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
          (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)
    (e_local_fit_weighted :
      ∀ (d : ℕ) [NeZero d],
      ∃ C : ℝ, 0 < C ∧
      ∀ (M : ABKModel d) (cstar Cscalar : ℝ), 0 < cstar → 0 < Cscalar →
      (∀ j : ℤ,
        |1 - Real.sqrt (M.nu ^ 2 + cstar * M.gamma⁻¹ * (3 : ℝ) ^ (2 * M.gamma * (j : ℝ))) /
          sigmaBar M j| ≤ Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ∧
        Cscalar * Real.sqrt M.gamma * |Real.log M.gamma| ≤ 1 / 4 ∧
        (sigmaBar M j)⁻¹ * (3 : ℝ) ^ (M.gamma * (j : ℝ)) ≤
          (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt M.gamma) →
      ∀ (x : Vec d) (b L : ℤ), b ≤ L → ∀ ω : ℤ → ShellField d,
      ∀ (u : H1Function (cube x b)) (g : VectorL2 (cube x b)),
      IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube x b) u g →
      normalizedSize M b (cube x b) u g < ⊤ →
      ∀ i : ℤ, i ≤ b →
      let eps := fun j ↦ min 1 (homogenizationError x j (1 / 16)
        (fun y ↦ coeffField M.nu L ω y - coarseShellAverage x j L ω) (sigmaBar M j))
      affineExcessScaled i (cube x i) u.toFun ≤
        C * (3 : ℝ) ^ (-(b - i)) * affineExcessScaled b (cube x b) u.toFun +
        C * (3 : ℝ) ^ (-((b : ℝ) - i) / 4) * (sizeDelta M b (cube x b) g).toReal +
        C * ∑ j ∈ Finset.Ioc i b, (3 : ℝ) ^ (-(j - i)) * eps j *
          oscillationScaled j (cube x j) u.toFun) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (g : ℕ), ∀ a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2),
    ∀ (ξ : Vec d) (x : Vec d), x ∈ Metric.closedBall (triadicLatticePoint n a) (5 / 6 * (3 : ℝ) ^ n) →
    ∀ ω : ℤ → ShellField d,
      let m := n + 2 + (g : ℤ)
      let y := triadicLatticePoint n a
      let F := harmonicCubeFun M 0 m ω ξ
      let A := startupAffine M n g y ξ ω
      let E (i : ℤ) := affineExcessScaled i (cube x i) F
      let B (i : ℤ) := homogenizationError x i (1 / 16)
        (fun w ↦ coeffField M.nu m ω w - coarseShellAverage x i m ω) (sigmaBar M i) *
        oscillationScaled i (cube x i) F
      (∑' k : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (n - (k : ℤ)) * E (n - (k : ℤ)))) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ n *
          oscillationScaled (n + 2) (cube y (n + 2)) (fun w ↦ F w - A w)) +
        ENNReal.ofReal C * ∑' k : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (n - (k : ℤ)) * B (n - (k : ℤ))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨_, _, hs⟩ := e_app_scalar
  obtain ⟨S, γ₀, hS, hγ₀, hγ₀', hs⟩ := hs cstar hcstar.1 hcstar.2
  obtain ⟨C, hC, he⟩ := e_local_fit_weighted d
  let P := (3 : ℝ) ^ ((d : ℝ) + 2)
  have hP : 0 < P := by dsimp [P]; positivity
  refine ⟨2 * C * (1 + P), γ₀, by positivity, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγ' M hM hR n g a ha ξ x hx ω m y F A E B
  have hsub := (startup_child_subset hx).trans (startup_parent_subset ha)
  have hxopen := (Model.cube_isDomain x n).1
  obtain ⟨u, huf, _, hu⟩ := startup_harmonic_h1 M 0 m ω ξ
  let v := u.restrict hxopen hsub
  have hv : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x n) v (0 : VectorL2 (cube x n)) := by
    have hw := isDivFormWeakSolutionOn_restrict hxopen hsub hu
    intro φ
    refine (hw φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict (cube x n))] with w hw'
    rw [hw']
  have hfin : normalizedSize M n (cube x n) v 0 < ⊤ := by
    unfold normalizedSize
    rw [startup_sizeDelta_zero, add_zero]
    exact ENNReal.ofReal_lt_top
  have hrec (i : ℤ) (hi : i ≤ n) : E i ≤ C * (3 : ℝ) ^ (-(n - i)) * E n +
      C * ∑ j ∈ Finset.Ioc i n, (3 : ℝ) ^ (-(j - i)) * B j := by
    have hf (j : ℤ) (hj : j ≤ n) : v.toFun =ᵐ[volume.restrict (cube x j)] F := by
      have hsmall : cube x j ⊆ cube x n := by
        rw [Prelim.cube_subset_cube_iff hj, sub_self, norm_zero, mul_zero, sub_nonneg]
        exact zpow_le_zpow_right₀ (by norm_num) hj
      exact ae_restrict_of_ae_restrict_of_subset (hsmall.trans hsub) huf
    have hex (j : ℤ) (hj : j ≤ n) : affineExcessScaled j (cube x j) v.toFun = E j := by
      unfold E affineExcessScaled
      rw [affineExcessRaw_congr_ae (hf j hj)]
    have h := he M cstar S hcstar.1 (zero_lt_one.trans_le hS)
      (by rw [hM.1]; exact hs γ hγ hγ' M hM hR)
      x n m (by dsimp [m]; omega) ω v 0 hv hfin i hi
    dsimp only at h
    rw [hex i hi, hex n le_rfl, startup_sizeDelta_zero, ENNReal.toReal_zero, mul_zero, add_zero] at h
    refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hC.le) _)
    intro j hj
    rw [startup_oscillation_congr j (hf j (Finset.mem_Ioc.1 hj).2)]
    unfold B
    have hosc := oscillationScaled_nonneg j (cube x j) F
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(j - i)))) hosc
  have hB (i : ℤ) : 0 ≤ B i :=
    mul_nonneg (Real.sqrt_nonneg _) (oscillationScaled_nonneg _ _ _)
  have hsum := startup_scaled_recurrence_sum n hC.le E B
    (mul_nonneg (by positivity) (affineExcessRaw_nonneg (cube x n) F)) hB hrec
  have hinit := (startup_initial_excess M n g a ha ξ ω x hx).2
  have hosc := oscillationScaled_nonneg (n + 2) (cube y (n + 2)) (fun w ↦ F w - A w)
  refine hsum.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))
  · calc
      _ ≤ 2 * C * (3 : ℝ) ^ n * (P *
          oscillationScaled (n + 2) (cube y (n + 2)) (fun w ↦ F w - A w)) :=
        mul_le_mul_of_nonneg_left hinit (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ 2 * C * (3 : ℝ) ^ n by positivity) hosc]
  · nlinarith only [mul_nonneg hC.le hP.le]

end AZCondensed.Startup
