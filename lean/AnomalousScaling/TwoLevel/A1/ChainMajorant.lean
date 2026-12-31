module

public import AnomalousScaling.TwoLevel.Defs.Error
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.TwoLevel.A1.ShellMoments
import AnomalousScaling.Root.Moments.Levels

/-!
# The two chain envelopes

The cut-dependent window variables enter exactly the polynomial of
AZ 09:428–432. The shell factors depend only on the fresh coordinates.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The chain cube at scale (j), using the parent centre at the top. -/
@[expose] def parentChainCentre (x y : Vec d) (m j : ℤ) : Vec d :=
  if j = m then x else y

/-- The sum of the normalized fresh shell sizes on the enlarged chain cube. -/
@[expose] noncomputable def parentChainShellSum (γ : ℝ) (x y : Vec d) (L m j : ℤ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑ k ∈ Finset.Ioc L m, Root.shellSize γ k
    (cube (parentChainCentre x y m j) j + Set.univ.pi fun _ : Fin d ↦
      Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) (ω k)

/-- The polynomial of the chain majorant before the common outside multiplier. -/
@[expose] noncomputable def parentChainWindowSum (M : ABKModel d) (s b B : ℝ)
    (x y : Vec d) (L m : ℤ) (Y0 Yn : (ℤ → ShellField d) → ℝ≥0∞) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑ j ∈ Finset.Ioc L m,
    let E (r : ℝ) := ENNReal.ofReal (cubeError M r (parentChainCentre x y m j) j L ω)
    E (1 / 16) * Y0 ω + (ENNReal.ofReal (b * B) * E (s / 8) * (1 + E (s / 8)) * Y0 ω +
      ENNReal.ofReal b * Yn ω) * parentChainShellSum M.gamma x y L m j ω

theorem measurable_parentChainShellSum {G : MeasurableSpace (ℤ → ShellField d)}
    (γ : ℝ) (x y : Vec d) (L m j : ℤ)
    (hG : ∀ k ∈ Finset.Ioc L m, Measurable[G] fun ω : ℤ → ShellField d ↦ ω k) :
    Measurable[G] (parentChainShellSum γ x y L m j) := by
  exact Finset.measurable_fun_sum _ fun k hk ↦
    (Root.measurable_shellSize γ k _).comp (hG k hk)

private theorem measurable_parentChainError [NeZero d] (M : ABKModel d) {s : ℝ} (hs : 0 < s)
    (x : Vec d) {L j : ℤ} (hj : L < j) : Measurable (cubeError M s x j L) := by
  have he (ω : ℤ → ShellField d) : cubeError M s x j L ω =
      homogErrorS s 1 x j (coeffField M.nu L ω).toFun (sigmaBar M L) := by
    simp only [cubeError, ite_eq_right (not_le_of_gt hj), sub_zero, min_eq_right hj.le]
  simp only [show cubeError M s x j L = _ from funext he]
  exact Root.measurable_rootHomogError M (one_mem _) x j L hs (Annealed.sigmaBar M L).2

theorem aemeasurable_parentChainWindowSum [NeZero d] (M : ABKModel d) {s : ℝ} (hs : 0 < s)
    (b B : ℝ) (x y : Vec d) (L m : ℤ) {Y0 Yn : (ℤ → ShellField d) → ℝ≥0∞}
    (hY0 : AEMeasurable Y0 M.P.toMeasure) (hYn : AEMeasurable Yn M.P.toMeasure) :
    AEMeasurable (parentChainWindowSum M s b B x y L m Y0 Yn) M.P.toMeasure := by
  refine Finset.aemeasurable_fun_sum _ fun j hj ↦ ?_
  have hE (r : ℝ) (hr : 0 < r) := (measurable_parentChainError M hr (parentChainCentre x y m j)
    (Finset.mem_Ioc.1 hj).1).ennreal_ofReal.aemeasurable (μ := M.P.toMeasure)
  have hS := (measurable_parentChainShellSum M.gamma x y L m j
    (fun k _ ↦ measurable_pi_apply k)).aemeasurable (μ := M.P.toMeasure)
  exact ((hE _ (by norm_num)).mul hY0).add
    ((((((hE _ (by positivity)).const_mul _).mul
      ((hE _ (by positivity)).const_add 1)).mul hY0).add (hYn.const_mul _)).mul hS)

/-- The shell multiplier in one chain cube has norm (O(h\sqrt{p+h}))
at the enlarged orders of the chain calculation. -/
theorem exists_eLpNorm_parentChainShellSum_le (d J₀ Nstar : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (x y : Vec d) (L m j : ℤ) (h : ℕ), 1 ≤ h →
      L ≤ m → m - L ≤ (J₀ : ℤ) * h → L < j → j ≤ m → m - L ≤ (Nstar : ℤ) * h →
      ∀ p q : ℝ, 1 ≤ p → q ∈ Set.Icc 1 (2 * Q * p) →
      eLpNorm (parentChainShellSum M.gamma x y L m j) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * h * Real.sqrt (p + h)) := by
  obtain ⟨A, hA, hs⟩ := exists_eLpNorm_shellSize_freshForcing_le d Nstar
  refine ⟨A * (1 + (J₀ : ℝ)) * Real.sqrt (2 * Q), by positivity, ?_⟩
  intro M x y L m j h hh hLm hJ hj hjm hN p q hp hq
  let S := Finset.Ioc L m
  let f (k : ℤ) (ω : ℤ → ShellField d) := Root.shellSize M.gamma k
    (cube (parentChainCentre x y m j) j + Set.univ.pi fun _ : Fin d ↦
      Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) (ω k)
  have hfun : parentChainShellSum M.gamma x y L m j = ∑ k ∈ S, f k := by
    funext ω
    simp only [parentChainShellSum, S, f, Finset.sum_apply]
  rw [hfun]
  refine (eLpNorm_sum_le (by simpa using ENNReal.ofReal_le_ofReal hq.1)).trans ?_
  have hQ' : 1 ≤ 2 * Q := by linarith
  have hsq : Real.sqrt (q + h) ≤ Real.sqrt (2 * Q) * Real.sqrt (p + h) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hhQ : (h : ℝ) ≤ 2 * Q * h := le_mul_of_one_le_left (Nat.cast_nonneg h) hQ'
    exact Real.sqrt_le_sqrt (by rw [mul_add]; exact add_le_add hq.2 hhQ)
  have hcard : (S.card : ℝ) ≤ (J₀ : ℝ) * h := by
    rw [show S.card = (m - L).toNat from Int.card_Ioc L m]
    exact_mod_cast (show ((m - L).toNat : ℤ) ≤ (J₀ : ℤ) * h by
      rwa [Int.toNat_of_nonneg (sub_nonneg.2 hLm)])
  calc
    _ ≤ ∑ _k ∈ S, ENNReal.ofReal (A * Real.sqrt (q + h)) := by
      refine Finset.sum_le_sum fun k hk ↦ hs M _ j k h hh ?_ q hq.1
      have := (Finset.mem_Ioc.1 hk).1
      omega
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.sum_const, nsmul_eq_mul]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ((J₀ : ℝ) * h) * (A * (Real.sqrt (2 * Q) * Real.sqrt (p + h))) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left hsq hA.le) (by positivity) (by positivity)
        _ ≤ _ := by
          have hJ' : (J₀ : ℝ) ≤ 1 + J₀ := by linarith
          have hnon : 0 ≤ A * Real.sqrt (2 * Q) * h * Real.sqrt (p + h) := by positivity
          convert mul_le_mul_of_nonneg_right hJ' hnon using 1 <;> ring

end AnomalousScaling.TwoLevel
