module

public import IntermittentField.Inviscid.Balance.Rigid.Bound
public import IntermittentField.Inviscid.Balance.Rigid.Const
public import IntermittentField.Inviscid.Balance.Rigid.Unif
import IntermittentField.Genealogy.Config.Cells
import IntermittentField.Inviscid.Negative.Path.Solution
import SpontaneousStochasticity.Domain.Close.GradientTest
import AnomalousScaling.Model.Core.Facts

/-!
# Lemma 7.4 (rigidity)

`sections/07-inviscid.tex:226-242`. On `Ω₂` (`ivbalEvent`), if the local energies `∫_D χ ν_n |∇u^{ν_n}[ξ]|²` have
limits `𝓘(χ)` (the first limit of (e.inv.balance)) and `𝓘(χ) = 0` for every `χ ≥ 0` in `C_c^∞(V)`, then the inviscid
limit `u_ξ` is constant on each connected component of `V`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `∫_D u_ξ ∂_iφ = 0` for `φ ∈ C_c^∞(V)`: the distributional gradient of `u_ξ` vanishes in `V` (07:238-240). -/
private theorem ivbal_rigid_weak [NeZero d]
    (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (hγ : M.gamma ≤ 1)
    (hσ : Tendsto (fun n ↦ sigmaBar { M with nu := (ivbalNu σ₀ n).1, nu_pos := (ivbalNu σ₀ n).2 } 0) atTop
      (𝓝 σ₀.1))
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) {u : Vec d → ℝ}
    (hu : IsInviscidLimit 0 ξ ω u) {V : Set (Vec d)} (hV : IsOpen V) (hVD : V ⊆ cube 0 0)
    (I : (Vec d → ℝ) → ℝ)
    (hI : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ V →
      Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0, χ x * ((ivbalNu σ₀ n).1 *
        vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField (ivbalNu σ₀ n).1 0 ω)
          (coeffField_isUniformlyElliptic (ivbalNu σ₀ n).2 0 ω (cube_isDomain 0 0).2.1) ξ 0 x)))
        atTop (𝓝 (I χ)))
    (h0 : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ V → (∀ x, 0 ≤ χ x) →
      I χ = 0)
    {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) (i : Fin d) :
    ∫ x in cube (0 : Vec d) 0, u x * fderiv ℝ φ x (basisVec i) = 0 := by
  classical
  obtain ⟨-, hKfin, hlim, -, -⟩ := hω
  have hγ' : ivbalExp M < 2 := by unfold ivbalExp; linarith
  -- a subsequence on which `K_{a,ν_n}` is bounded
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, ∃ᶠ n in atTop, (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω).toReal ≤ Kb := by
    set f : ℕ → ℝ≥0∞ := fun n ↦ ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω +
      ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ n) ω) ^ 2 with hf
    have hlt : liminf f atTop < liminf f atTop + 1 := ENNReal.lt_add_right hlim one_ne_zero
    refine ⟨(liminf f atTop + 1).toReal, (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).mono fun n hn ↦ ?_⟩
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hlim.lt_top, ENNReal.one_lt_top⟩).ne
      (le_self_add.trans hn.le)
  -- the cutoff and the scale
  obtain ⟨χ, hχ0, hχ1⟩ := SpontaneousStochasticity.Domain.domain_exists_nonneg_cutoff ⟨V, hV⟩ hc.isCompact hs
  obtain ⟨δ, hδ, hδs⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_interior hχ1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (Real.sqrt d + 1) by positivity)
    (show (3 : ℝ)⁻¹ < 1 by norm_num)
  set n₀ : ℤ := -(m : ℤ) with hn₀def
  have hn₀ : n₀ ≤ 0 := by omega
  have hsmall : Real.sqrt d * (3 : ℝ) ^ n₀ ≤ δ := by
    have h3 : (3 : ℝ) ^ n₀ = (3⁻¹) ^ m := by rw [hn₀def, zpow_neg, zpow_natCast, inv_pow]
    rw [h3]
    have := (lt_div_iff₀ (by positivity)).1 hm
    nlinarith [Real.sqrt_nonneg d, pow_pos (show (0 : ℝ) < 3⁻¹ by norm_num) m]
  set T : Set (Fin d → ℤ) := cellOf n₀ '' tsupport φ with hTdef
  have hT : ∀ x, φ x ≠ 0 → cellOf n₀ x ∈ T := fun x hx ↦ ⟨x, subset_tsupport φ hx, rfl⟩
  have hW1 : ∀ x ∈ cellOf n₀ ⁻¹' T, χ x = 1 := by
    rintro x ⟨y, hy, hxy⟩
    have := Metric.mem_cthickening_of_dist_le x y δ _ hy ((ivbal_dist_of_cellOf hxy).trans hsmall)
    have h1 : x ∈ {z | χ z = 1} := interior_subset (hδs this)
    exact h1
  obtain ⟨C, hC0, hCb⟩ := ivbal_rigid_bound hγ' hφ hc hn₀ hT
  have hDm : MeasurableSet (cube (0 : Vec d) 0) := measurableSet_cube 0 0
  have hWm : MeasurableSet (cellOf n₀ ⁻¹' T) := gnsplit_measurable_cellOf n₀ (Set.to_countable T).measurableSet
  choose uu ww hsol hfun hgr hfe hge using fun n ↦ ivneg_affine_solution (ivbalNu σ₀ n) ω ξ
  set g : ℕ → Vec d → Vec d := fun n ↦ solutionGrad (cube 0 0) (cube_isDomain 0 0)
    (coeffField (ivbalNu σ₀ n).1 0 ω) (coeffField_isUniformlyElliptic (ivbalNu σ₀ n).2 0 ω
      (cube_isDomain 0 0).2.1) ξ 0 with hgdef
  set σn : ℕ → ℝ := fun n ↦ sigmaBar { M with nu := (ivbalNu σ₀ n).1, nu_pos := (ivbalNu σ₀ n).2 } 0 with hσn
  have hσpos : ∀ n, 0 < σn n := fun n ↦ (Annealed.sigmaBar _ _).2
  set E : ℕ → ℝ := fun n ↦ ∫ x in cube (0 : Vec d) 0 ∩ cellOf n₀ ⁻¹' T, vecNormSq ((uu n).grad x) with hE
  set B : ℕ → ℝ := fun n ↦ (ivbalNu σ₀ n).1 * E n / σn n with hB
  have hE0 : ∀ n, 0 ≤ E n := fun n ↦ integral_nonneg fun _ ↦ vecNormSq_nonneg _
  have hB0 : ∀ n, 0 ≤ B n := fun n ↦ div_nonneg (mul_nonneg (ivbalNu σ₀ n).2.le (hE0 n)) (hσpos n).le
  -- the energy on the cells is controlled by the `χ`-energy
  set Ê : ℕ → ℝ := fun n ↦ ∫ x in cube (0 : Vec d) 0, χ x * ((ivbalNu σ₀ n).1 * vecNormSq (g n x)) with hÊ
  have hBle : ∀ n, B n ≤ Ê n / σn n := fun n ↦ by
    refine div_le_div_of_nonneg_right ?_ (hσpos n).le
    obtain ⟨Cχ, hCχ⟩ := χ.continuous.bounded_above_of_compact_support χ.hasCompactSupport
    have hint : IntegrableOn (fun x ↦ vecNormSq ((uu n).grad x)) (cube (0 : Vec d) 0) :=
      integrableOn_vecNormSq_h1Grad (uu n)
    have hint' : IntegrableOn (fun x ↦ χ x * ((ivbalNu σ₀ n).1 * vecNormSq ((uu n).grad x)))
        (cube (0 : Vec d) 0) :=
      (hint.const_mul (ivbalNu σ₀ n).1).bdd_mul χ.continuous.aestronglyMeasurable
        (.of_forall hCχ)
    have h1 : (ivbalNu σ₀ n).1 * E n = ∫ x in cube (0 : Vec d) 0 ∩ cellOf n₀ ⁻¹' T,
        χ x * ((ivbalNu σ₀ n).1 * vecNormSq ((uu n).grad x)) := by
      rw [hE, ← integral_const_mul]
      exact setIntegral_congr_fun (hDm.inter hWm) fun x hx ↦ by rw [hW1 x hx.2, one_mul]
    have h2 : Ê n = ∫ x in cube (0 : Vec d) 0, χ x * ((ivbalNu σ₀ n).1 * vecNormSq ((uu n).grad x)) :=
      integral_congr_ae ((hge n).mono fun x hx ↦ by simp only [hgdef, hx])
    rw [h1, h2]
    exact setIntegral_mono_set hint' (.of_forall fun x ↦ mul_nonneg (hχ0 x)
      (mul_nonneg (ivbalNu σ₀ n).2.le (vecNormSq_nonneg _))) (.of_forall Set.inter_subset_left)
  have hÊ0 : Tendsto Ê atTop (𝓝 0) := by
    have := hI χ χ.contDiff χ.hasCompactSupport χ.tsupport_subset
    rwa [h0 χ χ.contDiff χ.hasCompactSupport χ.tsupport_subset hχ0] at this
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have : Tendsto (fun n ↦ Ê n / σn n) atTop (𝓝 (0 / σ₀.1)) := hÊ0.div hσ σ₀.2.ne'
    exact squeeze_zero hB0 hBle (by simpa using this)
  have hrlim : Tendsto (fun n ↦ C * Real.sqrt (Kb * B n)) atTop (𝓝 0) := by
    simpa using ((hBlim.const_mul Kb).sqrt).const_mul C
  -- the pairing
  set a : ℕ → ℝ := fun n ↦ ∫ x in cube (0 : Vec d) 0, (uu n).grad x i * φ x with ha
  have hbd : ∀ n, (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω).toReal ≤ Kb → |a n| ≤ C * Real.sqrt (Kb * B n) :=
    fun n hn ↦ (hCb M (ivbalNu σ₀ n) ω (uu n) (hsol n) (hKfin n) (B := B n) (by
      change _ * _ ≤ σn n * (_ * E n / σn n)
      rw [mul_div_assoc', mul_div_cancel_left₀ _ (hσpos n).ne']) i).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn (hB0 n))) hC0)
  have hdφ : Continuous (fun x ↦ fderiv ℝ φ x (basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hapair := ivbal_pairing_tendsto hu σ₀ hdφ (hc.fderiv_apply ℝ (basisVec i))
  have halim : Tendsto a atTop (𝓝 (-∫ x in cube (0 : Vec d) 0, u x * fderiv ℝ φ x (basisVec i))) := by
    refine hapair.neg.congr fun n ↦ ?_
    have hw := (uu n).hasWeakGradient i φ hφ hc (hs.trans hVD)
    have h1 : ∫ x in cube (0 : Vec d) 0, ivlim_sol 0 ξ ω (ivbalNu σ₀ n) x * fderiv ℝ φ x (basisVec i) =
        ∫ x in cube (0 : Vec d) 0, (uu n).toFun x * fderiv ℝ φ x (basisVec i) :=
      integral_congr_ae ((hfe n).mono fun x hx ↦ by beta_reduce; rw [hx]; rfl)
    rw [h1, hw, neg_neg]
  -- the conclusion: `∫_D u ∂_iφ = 0`
  exact neg_eq_zero.1 (abs_nonpos_iff.1 (le_of_tendsto_of_tendsto_of_frequently halim.abs hrlim (hKb.mono hbd)))

/-- **Lemma 7.4 (rigidity)** (07:226-242): on `Ω₂`, if the pathwise limits `𝓘(χ)` of the local energies
`∫_D χ ν_n |∇u^{ν_n}[ξ]|²` (the first limit of (e.inv.balance), with `𝓘_ξ(χ) = -⟨j_ξ, u_ξ∇χ⟩` of ivbal3) vanish for every
`χ ≥ 0` in `C_c^∞(V)`, then `u_ξ` is constant on each connected component of `V ⊆ D`. The hypothesis `hσ` is
`σ̄_0(ν_n) → σ̄_0(0) = σ₀ > 0` (it makes `ν/σ̄_0(ν)` comparable to `ν`, 07:237). -/
theorem ivbal_rigidity [NeZero d]
    (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (hγ : M.gamma ≤ 1)
    (hσ : Tendsto (fun n ↦ sigmaBar { M with nu := (ivbalNu σ₀ n).1, nu_pos := (ivbalNu σ₀ n).2 } 0) atTop
      (𝓝 σ₀.1))
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbalEvent M σ₀) (ξ : Vec d) {u : Vec d → ℝ}
    (hu : IsInviscidLimit 0 ξ ω u) {V : Set (Vec d)} (hV : IsOpen V) (hVD : V ⊆ cube 0 0)
    (I : (Vec d → ℝ) → ℝ)
    (hI : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ V →
      Tendsto (fun n ↦ ∫ x in cube (0 : Vec d) 0, χ x * ((ivbalNu σ₀ n).1 *
        vecNormSq (solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField (ivbalNu σ₀ n).1 0 ω)
          (coeffField_isUniformlyElliptic (ivbalNu σ₀ n).2 0 ω (cube_isDomain 0 0).2.1) ξ 0 x)))
        atTop (𝓝 (I χ)))
    (h0 : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ V → (∀ x, 0 ≤ χ x) →
      I χ = 0) :
    ∀ x ∈ V, ∀ y ∈ connectedComponentIn V x, u y = u x := by
  refine ivbal_const_of_weak_gradient hV hu.1.continuousOn fun i φ hφ hc hs ↦ ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube (0 : Vec d) 0)]
  · exact ivbal_rigid_weak M σ₀ hγ hσ hω ξ hu hV hVD I hI h0 hφ hc hs i
  · intro x hx
    have : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ φ)
      fun hx' ↦ hx (hVD (hs (tsupport_fderiv_subset ℝ hx')))
    simp [this]

end IntermittentField
