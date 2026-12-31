module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Means
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.ShellOsc
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Fresh.Inner.Dilation
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Field
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.CellField
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.OneShell
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Orthogonal

/-! # The fluctuation of the tilted shells

Step D4 of `sections/13-bshells.tex` (e.bsD.fl). The solution driven by the centred parts of the
shells `k ∈ (b, r]` under the tilted law has on `□_l` an oscillation of second moment at most
`C (r - l + 1) γ`. The proof sums orthogonal contributions: the shell `k` contributes
`3^{2γk} min {1, 9^{k-l} (1 + r - k)}`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Homogenization.Book.Ch02 Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section3.Provider.Stream
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Fresh
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent (scaledField scaledField_apply)

open scoped Pointwise

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ} [NeZero d]

theorem shellOsc_subShell {l r : ℤ} (h : l ≤ r) (ξ : Vec d) (j f : ShellField d) :
    shellOsc h ξ (subShell j f) = shellOsc h ξ j - shellOsc h ξ f := by
  refine eq_sub_iff_add_eq.2 ?_
  have h1 := shellOsc_eq_sum h Finset.univ ξ ![subShell j f, f] (j := j) fun x _ ↦ by
    rw [Fin.sum_univ_two]
    change Matrix.mulVec _ _ = Matrix.mulVec _ _ + Matrix.mulVec _ _
    rw [← Matrix.add_mulVec]
    simp
  rw [Fin.sum_univ_two] at h1
  exact h1.symm

omit [NeZero d] in
/-- The equation `-σ Δψ = ∇·G` in `□_r` in the form of `SolvesLaplace`. -/
theorem isDivFormWeakSolutionOn_iff_solvesLaplace {r : ℤ} {σ : ℝ} (hσ : 0 < σ)
    (ψ : H10Function (cube (0 : Vec d) r)) (G : Vec d → Vec d) :
    IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube (0 : Vec d) r) ψ.toH1Function G ↔
      SolvesLaplace r (fun x ↦ σ⁻¹ • G x) ψ := by
  refine forall_congr' fun φ ↦ ?_
  have h3 (x : Vec d) : vecDot (matVecMul (σ • (1 : Mat d)) (ψ.grad x)) (φ.grad x) =
      σ * vecDot (ψ.grad x) (φ.grad x) := by
    have : matVecMul (σ • (1 : Mat d)) (ψ.grad x) = σ • ψ.grad x := by
      change Matrix.mulVec _ _ = _
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [this, vecDot_smul_left]
  change ∫ x in cube (0 : Vec d) r, vecDot (matVecMul (σ • (1 : Mat d)) (ψ.grad x)) (φ.grad x) =
    -∫ x in cube (0 : Vec d) r, vecDot (G x) (φ.grad x) ↔ _
  simp only [h3, vecDot_smul_left, integral_const_mul]
  rw [← mul_neg, eq_inv_mul_iff_mul_eq₀ hσ.ne']

/-- The solution of `-σ Δψ = ∇·(∑_k (ω_k - F_k) ξ)` through the vectors of the shells. -/
theorem cubeOscillation_eq_norm_sum {l r : ℤ} (h : l ≤ r) (K : Finset ℤ) (ω F : ℤ → ShellField d)
    (ξ : Vec d) {σ : ℝ} (hσ : 0 < σ) (ψ : H10Function (cube (0 : Vec d) r))
    (hψ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube (0 : Vec d) r) ψ.toH1Function
      fun x ↦ matVecMul (∑ k ∈ K, (ω k x - F k x)) ξ) :
    cubeOscillation (cube (0 : Vec d) l) l ψ.toH1Function.toFun =
      σ⁻¹ * ‖∑ k ∈ K, shellOsc h ξ (subShell (ω k) (F k))‖ := by
  have h4 (x : Vec d) : σ⁻¹ • matVecMul (∑ k ∈ K, (ω k x - F k x)) ξ =
      ∑ k ∈ K, σ⁻¹ • matVecMul (subShell (ω k) (F k) x) ξ := by
    rw [← Finset.smul_sum]
    congr 1
    exact Matrix.sum_mulVec _ _ _
  have h1 := (isDivFormWeakSolutionOn_iff_solvesLaplace hσ ψ _).1 hψ
  simp only [h4] at h1
  rw [← norm_sum_smul_shellOsc h K (fun _ ↦ σ⁻¹) ξ (fun k ↦ subShell (ω k) (F k)) (fun x _ ↦ rfl) h1,
    ← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ.le)]

/-- The contribution of the shell `k` to the oscillation on `□_l`. -/
private noncomputable def shellShare (γ : ℝ) (l r k : ℤ) : ℝ :=
  (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (γ * k) *
    if k ≤ l then ((3 : ℝ) ^ (-(l - k))) ^ 2 * (1 + ((r - k : ℤ) : ℝ)) else 1

/-- The second moment of one centred shell. -/
private theorem exists_centred_shell_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l r : ℤ) (h : l ≤ r) (k : ℤ), k ≤ r → ∀ ξ : Vec d, vecNorm ξ = 1 →
      ∀ M : ABKModel d, PointRangeDependence M →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ (S : Finset ℤ) (F : ℤ → ShellField d),
      (∀ x a b, F k x a b = ∫ ω, ω k x a b ∂stackTilt M β Z A S) →
      let Y := fun ω : ℤ → ShellField d ↦ shellOsc h ξ (subShell (ω k) (F k))
      MemLp Y 2 (stackTilt M β Z A S) ∧ ∫ ω, Y ω ∂stackTilt M β Z A S = 0 ∧
        ∫ ω, ‖Y ω‖ ^ 2 ∂stackTilt M β Z A S ≤ C * shellShare M.gamma l r k := by
  obtain ⟨C, hC, hvar⟩ := exists_shellOsc_variance_le d hd
  refine ⟨C, hC, fun l r h k hk ξ hξ M hs Z A hA β hβ hβ₁ S F hF ↦ ?_⟩
  intro Y
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = if k ∈ S then Z else ∅ := ⟨_, rfl⟩
  have hA' : ∀ z ∈ Z', IsTiltMatrix (A z) := fun z hz ↦ hA z (by
    rw [hZ'] at hz
    split_ifs at hz with h
    · exact hz
    · simp at hz)
  let N (ω : ℤ → ShellField d) := normalizedShell M.gamma k 0 (ω k)
  have hN : Measurable N := measurable_normalizedCoord M k
  have hlaw : (stackTilt M β Z A S).map N = shellTilt M β Z' A :=
    hZ' ▸ map_normalizedCoord_stackTilt hs hA hβ hβ₁ S k
  obtain ⟨f, hf⟩ : ∃ f, f = normalizedShell M.gamma k 0 (F k) := ⟨_, rfl⟩
  have hT := isProbabilityMeasure_shellTilt hs hA' hβ hβ₁
  have hi (x : Vec d) (a b : Fin d) := memLp_entry_shellTilt hs hA' hβ hβ₁ x a b
  have hfm (x : Vec d) (a b : Fin d) : f x a b = ∫ j : ShellField d, j x a b ∂shellTilt M β Z' A := by
    have h1 := hi x a b
    rw [← hlaw] at h1 ⊢
    rw [integral_map hN.aemeasurable h1.aestronglyMeasurable, hf, normalizedShell_apply]
    simp only [N, normalizedShell_apply, Matrix.smul_apply, smul_eq_mul, integral_const_mul, hF]
  let G (j : ShellField d) := shellOsc (sub_le_sub_right h k) ξ j - shellOsc (sub_le_sub_right h k) ξ f
  have hmean := integral_shellOsc (sub_le_sub_right h k) (Q := shellTilt M β Z' A) (g := id)
    measurable_id ξ (memLp_oneShellForcing hs hA' hβ hβ₁ (r' := r - k) ξ _ measurable_id zero_le_one
      fun j x hx ↦ ⟨x, hx, (one_mul _).ge⟩)
    (fun x a b ↦ ⟨hi x a b, hfm x a b⟩)
  simp only [id] at hmean
  obtain ⟨h1, h2, h3⟩ := hvar (l - k) (r - k) (sub_le_sub_right h k) (sub_nonneg.2 hk) ξ hξ M hs Z' A hA'
    β hβ hβ₁
  rw [hmean] at h2 h3
  obtain ⟨c, hc⟩ : ∃ c, c = (3 : ℝ) ^ (M.gamma * k) := ⟨_, rfl⟩
  have hnorm (ω : ℤ → ShellField d) : ‖Y ω‖ = c * ‖G (N ω)‖ := by
    have h4 : subShell (ω k) (F k) = scaledField M.gamma k 0 (subShell (N ω) f) := by
      refine ShellField.ext fun x ↦ ?_
      rw [scaledField_apply, subShell_apply, subShell_apply, smul_sub, ← scaledField_apply,
        ← scaledField_apply, scaledField_normalizedShell, hf, scaledField_normalizedShell]
    simp only [Y, G]
    rw [h4, norm_shellOsc_scaledField, shellOsc_subShell, hc]
  have hGc : Continuous G := (continuous_shellOsc _ ξ).sub continuous_const
  have hYm : AEStronglyMeasurable Y (stackTilt M β Z A S) := by
    have h5 : Y = fun ω ↦ shellOsc h ξ (ω k) - shellOsc h ξ (F k) :=
      funext fun ω ↦ shellOsc_subShell h ξ _ _
    rw [h5]
    exact (((continuous_shellOsc h ξ).stronglyMeasurable.comp_measurable
      (measurable_pi_apply k)).sub stronglyMeasurable_const).aestronglyMeasurable
  have hGm : MemLp G 2 (shellTilt M β Z' A) := h1.sub (memLp_const _)
  have hGN : MemLp (fun ω ↦ G (N ω)) 2 (stackTilt M β Z A S) :=
    (hlaw ▸ hGm).comp_of_map hN.aemeasurable
  have hQ := isProbabilityMeasure_stackTilt hs hA hβ hβ₁ S
  have hYL : MemLp Y 2 (stackTilt M β Z A S) := hGN.of_le_mul (c := c) hYm (.of_forall fun ω ↦
    (hnorm ω).le)
  refine ⟨hYL, ?_, ?_⟩
  · have h5 (x : Vec d) (a b : Fin d) :
        Integrable (fun ω : ℤ → ShellField d ↦ ω k x a b) (stackTilt M β Z A S) := by
      have h6 := hi (((3 : ℝ) ^ k)⁻¹ • (x - 0)) a b
      rw [← hlaw] at h6
      refine ((h6.comp_measurable hN).const_mul c).congr (.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply, N]
      rw [eq_smul_normalizedShell M.gamma k 0 (ω k) x, hc]
      rfl
    have hg : Measurable (scaledField (d := d) M.gamma k 0) :=
      (ShellField.measurable_translate _).comp (ShellField.continuous_rescale _ _).measurable
    have h6 := memLp_oneShellForcing hs hA' hβ hβ₁ (r' := r - k) ξ (cube_isDomain (0 : Vec d) r).2.1 hg
      (b := c) (hc ▸ by positivity) fun j x hx ↦ ⟨((3 : ℝ) ^ k)⁻¹ • (x - 0), ?_, ?_⟩
    · rw [← hlaw] at h6
      have h7 := h6.comp_of_map hN.aemeasurable
      have h8 : (fun ω : ℤ → ShellField d ↦
          oneShellForcing (cube_isDomain (0 : Vec d) r).2.1 (ω k) ξ) =
          (fun j ↦ oneShellForcing (cube_isDomain (0 : Vec d) r).2.1 (scaledField M.gamma k 0 j) ξ) ∘ N :=
        funext fun ω ↦ by simp only [Function.comp_apply, N, scaledField_normalizedShell]
      rw [← h8] at h7
      have h9 := integral_shellOsc h (measurable_pi_apply k) ξ h7 fun x a b ↦ ⟨h5 x a b, hF x a b⟩
      have h10 : Y = fun ω ↦ shellOsc h ξ (ω k) - shellOsc h ξ (F k) :=
        funext fun ω ↦ shellOsc_subShell h ξ _ _
      have h11 : MemLp (fun ω : ℤ → ShellField d ↦ shellOsc h ξ (ω k)) 2 (stackTilt M β Z A S) := by
        refine (hYL.add (memLp_const (shellOsc h ξ (F k)))).congr_norm ?_ (.of_forall fun ω ↦ ?_)
        · exact ((continuous_shellOsc h ξ).stronglyMeasurable.comp_measurable
            (measurable_pi_apply k)).aestronglyMeasurable
        · simp only [Pi.add_apply, h10, sub_add_cancel]
      rw [h10, integral_sub (h11.integrable one_le_two) (integrable_const _), h9, integral_const,
        probReal_univ, one_smul, sub_self]
    · rw [sub_eq_add_neg r k, zero_cube_dilation, sub_zero, ← zpow_neg]
      exact Set.smul_mem_smul_set hx
    · rw [scaledField_apply, matrixOperatorNorm_smul_real, abs_of_pos (by positivity), hc]
  · have h5 : ∫ ω, ‖Y ω‖ ^ 2 ∂stackTilt M β Z A S = c * c * ∫ j, ‖G j‖ ^ 2 ∂shellTilt M β Z' A := by
      have h6 : Continuous fun j ↦ ‖G j‖ ^ 2 := hGc.norm.pow 2
      rw [← hlaw, integral_map hN.aemeasurable h6.aestronglyMeasurable,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [hnorm]
      ring
    rw [h5, shellShare, ← hc, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_self_nonneg c)
    split_ifs with hkl
    · exact h3
    · rw [mul_one]
      exact h2

private theorem sum_zpow_le (l : ℤ) (T : Finset ℤ) (hT : ∀ k ∈ T, k ≤ l) :
    ∑ k ∈ T, (3 : ℝ) ^ (-(l - k)) ≤ 3 / 2 := by
  have h1 : ∑ k ∈ T, (3 : ℝ) ^ (-(l - k)) = ∑ n ∈ T.image fun k ↦ (l - k).toNat, (1 / 3 : ℝ) ^ n := by
    rw [Finset.sum_image fun a ha b hb hab ↦ by
      have h1 := hT a ha
      have h2 := hT b hb
      have h3 : (l - a).toNat = (l - b).toNat := hab
      omega]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (hT k hk))
    rw [hn, Int.toNat_natCast, zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [h1]
  refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
    fun n _ ↦ by positivity).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The shares add up to at most `(5/2) 3^{2γr} (r - l + 1)`. -/
private theorem sum_shellShare_le {γ : ℝ} (hγ : 0 ≤ γ) {b l r : ℤ} (h : l ≤ r) :
    ∑ k ∈ Finset.Ioc b r, shellShare γ l r k ≤
      ((3 : ℝ) ^ (γ * r)) ^ 2 * (5 / 2 * ((r : ℝ) - l + 1)) := by
  have hrl : (0 : ℝ) ≤ (r : ℝ) - l := sub_nonneg.2 (by exact_mod_cast h)
  have h1 (k : ℤ) (hk : k ∈ Finset.Ioc b r) : shellShare γ l r k ≤ ((3 : ℝ) ^ (γ * r)) ^ 2 *
      if k ≤ l then ((r : ℝ) - l + 1) * (3 : ℝ) ^ (-(l - k)) else 1 := by
    have h2 : (3 : ℝ) ^ (γ * k) ≤ (3 : ℝ) ^ (γ * r) := by
      have : (k : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Ioc.1 hk).2
      gcongr
      norm_num
    rw [shellShare, ← sq]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) h2 2) ?_ ?_ (by positivity)
    · split_ifs with hkl
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hkl)
        have h3 : ((r - k : ℤ) : ℝ) = (r : ℝ) - l + n := by
          have : r - k = r - l + n := by omega
          rw [this]
          push_cast
          ring
        have h4 : (1 : ℝ) + n ≤ 3 ^ n := by
          exact_mod_cast (by have := Nat.lt_pow_self (n := n) (a := 3) (by norm_num); omega)
        rw [h3, hn, zpow_neg, zpow_natCast]
        have h5 : (0 : ℝ) < 3 ^ n := by positivity
        have h6 : 1 + ((r : ℝ) - l + n) ≤ ((r : ℝ) - l + 1) * 3 ^ n := by
          nlinarith [mul_nonneg hrl (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        calc ((3 : ℝ) ^ n)⁻¹ ^ 2 * (1 + ((r : ℝ) - l + n))
            ≤ ((3 : ℝ) ^ n)⁻¹ ^ 2 * (((r : ℝ) - l + 1) * 3 ^ n) := by gcongr
          _ = ((r : ℝ) - l + 1) * ((3 : ℝ) ^ n)⁻¹ := by field_simp
      · exact le_rfl
    · split_ifs with hkl
      · have : (0 : ℝ) ≤ ((r - k : ℤ) : ℝ) := by exact_mod_cast (sub_nonneg.2 (hkl.trans h))
        positivity
      · exact zero_le_one
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_ite, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 := sum_zpow_le l ((Finset.Ioc b r).filter fun k ↦ k ≤ l) fun k hk ↦ (Finset.mem_filter.1 hk).2
  have h3 : (((Finset.Ioc b r).filter fun k ↦ ¬k ≤ l).card : ℝ) ≤ (r : ℝ) - l := by
    have h4 : (Finset.Ioc b r).filter (fun k ↦ ¬k ≤ l) ⊆ Finset.Ioc l r := fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ioc, not_le] at hk ⊢
      exact ⟨hk.2, hk.1.2⟩
    have h5 := Finset.card_le_card h4
    rw [Int.card_Ioc] at h5
    have h6 : (((Finset.Ioc b r).filter fun k ↦ ¬k ≤ l).card : ℤ) ≤ r - l := by omega
    exact_mod_cast h6
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ (r : ℝ) - l + 1)
  linarith

/-- **(e.bsD.fl), for the vectors of the shells.** -/
theorem exists_sum_shellOsc_moment_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C₄ γ₀ : ℝ, 0 < C₄ ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ (S : Finset ℤ) (F : ℤ → ShellField d),
      (∀ k x a b, F k x a b = ∫ ω, ω k x a b ∂stackTilt M β Z A S) →
      ∀ (b l r : ℤ) (h : l ≤ r), b ≤ r → γ * ((r : ℝ) - b) ≤ 1 → ∀ ξ : Vec d, vecNorm ξ = 1 →
      let Y := fun ω : ℤ → ShellField d ↦
        (sigmaBar M b)⁻¹ * ‖∑ k ∈ Finset.Ioc b r, shellOsc h ξ (subShell (ω k) (F k))‖
      MemLp Y 2 (stackTilt M β Z A S) ∧
        ∫ ω, Y ω ^ 2 ∂stackTilt M β Z A S ≤ C₄ * ((r : ℝ) - l + 1) * γ := by
  obtain ⟨C, hC, hone⟩ := exists_centred_shell_le d hd
  obtain ⟨_, γ₀, _, hγ₀, hsig⟩ := Root.sigmaBar_root_bounds d hc
  refine ⟨C * (5 / 2) * 36 * (Real.sqrt cstar)⁻¹ ^ 2, γ₀, by positivity, hγ₀,
    fun M γ hM hγ Z A hA β hβ hβ₁ S F hF b l r h hbr hgap ξ hξ ↦ ?_⟩
  intro Y
  have hs : PointRangeDependence M := hM.2.2
  obtain ⟨hQ, hind, -, -⟩ := stackTilt_spec hs hA hβ hβ₁ S
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hY (k : ℤ) (hk : k ∈ Finset.Ioc b r) := hone l r h k (Finset.mem_Ioc.1 hk).2 ξ hξ M hs Z A hA β
    hβ hβ₁ S F (hF k)
  borelize (OscSpace d l r)
  have hsum := memLp_finsetSum (Finset.Ioc b r) fun k hk ↦ (hY k hk).1
  have hpair := integral_norm_sum_sq_eq (Finset.Ioc b r) (fun k hk ↦ (hY k hk).1)
    (fun k hk ↦ (hY k hk).2.1) fun i _ j _ hij ↦ by
      have hm (k : ℤ) : Measurable fun g : ShellField d ↦ shellOsc h ξ (subShell g (F k)) := by
        have : (fun g : ShellField d ↦ shellOsc h ξ (subShell g (F k))) =
            fun g ↦ shellOsc h ξ g - shellOsc h ξ (F k) := funext fun g ↦ shellOsc_subShell h ξ _ _
        rw [this]
        exact ((continuous_shellOsc h ξ).sub continuous_const).measurable
      exact (hind.indepFun hij).comp (hm i) (hm j)
  have hσ : 0 < sigmaBar M b := (Annealed.sigmaBar M b).2
  refine ⟨hsum.norm.const_mul _, ?_⟩
  have h1 : ∫ ω, Y ω ^ 2 ∂stackTilt M β Z A S ≤ ((sigmaBar M b)⁻¹) ^ 2 *
      (C * (((3 : ℝ) ^ (γ * r)) ^ 2 * (5 / 2 * ((r : ℝ) - l + 1)))) := by
    simp only [Y, mul_pow]
    rw [integral_const_mul, hpair]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k hk ↦ (hY k hk).2.2).trans ?_)
      (sq_nonneg _)
    rw [← Finset.mul_sum, hM.1]
    exact mul_le_mul_of_nonneg_left (sum_shellShare_le hγ0.le h) hC.le
  have h2 := (hsig M hM.2.1 (hM.1.trans_le hγ) b b le_rfl).1
  rw [hM.1] at h2
  have h3 : (sigmaBar M b)⁻¹ * (3 : ℝ) ^ (γ * r) ≤ 6 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ := by
    have h4 : (3 : ℝ) ^ (γ * r) = (3 : ℝ) ^ (γ * b) * (3 : ℝ) ^ (γ * ((r : ℝ) - b)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have h5 : (3 : ℝ) ^ (γ * ((r : ℝ) - b)) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap).trans_eq (Real.rpow_one 3)
    rw [h4, ← mul_assoc]
    refine (mul_le_mul h2 h5 (by positivity) (by positivity)).trans_eq ?_
    ring
  have h6 := pow_le_pow_left₀ (by positivity) h3 2
  have hrl : (0 : ℝ) ≤ (r : ℝ) - l := sub_nonneg.2 (by exact_mod_cast h)
  calc _ ≤ _ := h1
    _ = C * (5 / 2) * ((r : ℝ) - l + 1) * ((sigmaBar M b)⁻¹ * (3 : ℝ) ^ (γ * r)) ^ 2 := by ring
    _ ≤ C * (5 / 2) * ((r : ℝ) - l + 1) * (6 * (Real.sqrt cstar)⁻¹ * Real.sqrt γ) ^ 2 := by gcongr
    _ = C * (5 / 2) * ((r : ℝ) - l + 1) * (36 * (Real.sqrt cstar)⁻¹ ^ 2 * Real.sqrt γ ^ 2) := by ring
    _ = _ := by
        rw [Real.sq_sqrt hγ0.le]
        ring

/-- **(e.bsD.fl).** Let `F_k` be the means of the shells under the tilted law `P̃`, `b < r` scales with
`γ (r - b) ≤ 1` and `l ≤ r`. If `ψ` solves `-σ̄_b Δψ = ∇·(∑_{b < k ≤ r} (𝐣_k - F_k) ξ)` in `H¹₀(□_r)`
with a unit vector `ξ`, then `E_P̃[M(□_l; ψ)²] ≤ C₄ (r - l + 1) γ`. In the source `b = r - 3L - 3`,
`ξ = e_a` and `l ∈ {r - J, r - J + 2, r}`, for which `r - l + 1 ≤ J + 4`. -/
theorem exists_fluctuation_moment_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C₄ γ₀ : ℝ, 0 < C₄ ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ (S : Finset ℤ) (F : ℤ → ShellField d),
      (∀ k x a b, F k x a b = ∫ ω, ω k x a b ∂stackTilt M β Z A S) →
      ∀ (b l r : ℤ), l ≤ r → b ≤ r → γ * ((r : ℝ) - b) ≤ 1 → ∀ ξ : Vec d, vecNorm ξ = 1 →
      ∀ ψ : (ℤ → ShellField d) → H10Function (cube (0 : Vec d) r),
      (∀ ω, IsDivFormWeakSolutionOn (fun _ ↦ sigmaBar M b • (1 : Mat d)) (cube (0 : Vec d) r)
        (ψ ω).toH1Function fun x ↦ matVecMul (∑ k ∈ Finset.Ioc b r, (ω k x - F k x)) ξ) →
      MemLp (fun ω ↦ cubeOscillation (cube (0 : Vec d) l) l (ψ ω).toH1Function.toFun) 2
          (stackTilt M β Z A S) ∧
        ∫ ω, cubeOscillation (cube (0 : Vec d) l) l (ψ ω).toH1Function.toFun ^ 2
          ∂stackTilt M β Z A S ≤ C₄ * ((r : ℝ) - l + 1) * γ := by
  obtain ⟨C₄, γ₀, h1, h2, h3⟩ := exists_sum_shellOsc_moment_le d hd hc
  refine ⟨C₄, γ₀, h1, h2, fun M γ hM hγ Z A hA β hβ hβ₁ S F hF b l r h hbr hgap ξ hξ ψ hψ ↦ ?_⟩
  simp only [fun ω ↦ cubeOscillation_eq_norm_sum h _ ω F ξ (Annealed.sigmaBar M b).2 (ψ ω) (hψ ω)]
  exact h3 M γ hM hγ Z A hA β hβ hβ₁ S F hF b l r h hbr hgap ξ hξ

/-- **(e.bsD.fl)** in the notation of the source: `r_* = r - 3L - 3`, `l ∈ {r - J, r - J + 2, r}` and
`ξ = e_a`. -/
theorem exists_fluctuation_moment_le_source (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C₄ γ₀ : ℝ, 0 < C₄ ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → ∀ (S : Finset ℤ) (F : ℤ → ShellField d),
      (∀ k x a b, F k x a b = ∫ ω, ω k x a b ∂stackTilt M β Z A S) →
      ∀ J L : ℕ, 2 ≤ J → γ * (3 * L + 3) ≤ 1 → ∀ r l : ℤ, l = r - J ∨ l = r - J + 2 ∨ l = r →
      ∀ (a : Fin d) (ψ : (ℤ → ShellField d) → H10Function (cube (0 : Vec d) r)),
      (∀ ω, IsDivFormWeakSolutionOn (fun _ ↦ sigmaBar M (r - 3 * L - 3) • (1 : Mat d))
        (cube (0 : Vec d) r) (ψ ω).toH1Function
        fun x ↦ matVecMul (∑ k ∈ Finset.Ioc (r - 3 * L - 3) r, (ω k x - F k x)) (Pi.single a 1)) →
      MemLp (fun ω ↦ cubeOscillation (cube (0 : Vec d) l) l (ψ ω).toH1Function.toFun) 2
          (stackTilt M β Z A S) ∧
        ∫ ω, cubeOscillation (cube (0 : Vec d) l) l (ψ ω).toH1Function.toFun ^ 2
          ∂stackTilt M β Z A S ≤ C₄ * (J + 4) * γ := by
  obtain ⟨C₄, γ₀, hC₄, hγ₀, h⟩ := exists_fluctuation_moment_le d hd hc
  refine ⟨C₄, γ₀, hC₄, hγ₀, fun M γ hM hγ Z A hA β hβ hβ₁ S F hF J L hJ hγL r l hl a ψ hψ ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨h1, h2⟩ := h M γ hM hγ Z A hA β hβ hβ₁ S F hF (r - 3 * L - 3) l r (by omega) (by omega)
    (by push_cast; linarith) (Pi.single a 1) (by simp [Homogenization.Book.Ch02.vecNorm]) ψ hψ
  have h3 : ((r - J : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : r - J ≤ l)
  push_cast at h3
  exact ⟨h1, h2.trans (by gcongr <;> linarith)⟩

end QuenchedIntermittency.ShellTiltLaw
