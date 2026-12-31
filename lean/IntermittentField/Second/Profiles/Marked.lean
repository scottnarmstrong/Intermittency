module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.compositionPotential
public import IntermittentField.Second.Local.Defs

import AnomalousScaling.Exports.HarmonicP3
import IntermittentField.Second.C1.Basic
import IntermittentField.Second.Dirichlet.Proj
import IntermittentField.Second.Dirichlet.Shell
import IntermittentField.Second.Law.Basic
import IntermittentField.Second.Local.Represent
import IntermittentField.Second.Meas.Basic
import IntermittentField.Second.Pathwise.Skew
import IntermittentField.Second.Profiles.Fubini

/-! # The marked moments through the profiles of one shell (`sections/10-second.tex:100-109`)

(e.second.M): for the marks `L_k = ∂_l v_{k,e}(x)` of the unit shells `k₀ ≠ k₁`, the moments of
`⟨A₀₁ e, ∇𝔥⟩` and of `⟨C_{ij} e, ∇𝔥⟩ = -∫_D z_c Δ𝔥` against `L_{k₀} L_{k₁}` are integrals of
products of the Dirichlet profiles `𝖩_s`, `𝖴_s`, `𝖶_s`, `s = 3^{-k}`, of the law `μ₀` of one
shell (`scprof_A`, `scprof_C`). Both also give the integrability of the integrand in the shells.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Matrix Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The potential of the unit shell `k` is that of its shell at the scale `3^{-k}`. -/
private theorem scprof_response [NeZero d] (γ : ℝ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d)
    (b : Fin d) :
    (shellResponseC1 fun y ↦ unitShell γ m k ω ((3 : ℝ) ^ k • y) *ᵥ Pi.single b 1) =
      shellResponseC1 (soloc_datum ((3 : ℝ) ^ k)⁻¹ b (srlawShell γ m k ω)) := by
  congr 1
  funext y
  simp only [soloc_datum, inv_inv, srlawShell_apply]

/-- Joint measurability of the marked shell and of its marked potential and gradient. -/
private theorem scprof_measurable [NeZero d] (k : ℕ) (l e : Fin d) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    let s : ℝ := ((3 : ℝ) ^ k)⁻¹
    (∀ a c : Fin d, Measurable fun q : Vec d × ShellField d ↦
        q.2 (s⁻¹ • q.1) a c * soloc_L l e s x q.2) ∧
      (∀ b : Fin d, Measurable fun q : Vec d × ShellField d ↦
        shellResponseC1 (soloc_datum s b q.2) q.1 * soloc_L l e s x q.2) ∧
      ∀ b c : Fin d, Measurable fun q : Vec d × ShellField d ↦
        fderiv ℝ (shellResponseC1 (soloc_datum s b q.2)) q.1 (Pi.single c 1) *
          soloc_L l e s x q.2 := by
  intro s
  have hL : Measurable fun q : Vec d × ShellField d ↦ soloc_L l e s x q.2 :=
    (soloc_L_continuous l e s hx).measurable.comp measurable_snd
  have hdatum : ∀ (b : Fin d) (j : ShellField d),
      soloc_datum s b j = fun y ↦ j ((3 : ℝ) ^ k • y) *ᵥ Pi.single b 1 := fun b j ↦ by
    funext y
    simp only [soloc_datum, s, inv_inv]
  refine ⟨fun a c ↦ ?_, fun b ↦ ?_, fun b c ↦ ?_⟩
  · have h : Measurable fun q : Vec d × ShellField d ↦ (q.2 : Vec d → Mat d) q.1 a c :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun (y : Vec d) (j : ShellField d) ↦ (j : Vec d → Mat d) y a c)
        (fun j ↦ (continuous_apply c).comp ((continuous_apply a).comp j.contDiff_two.continuous))
        fun y ↦ ShellField.measurable_eval_entry y a c
    exact (h.comp ((measurable_fst.const_smul s⁻¹).prodMk measurable_snd)).mul hL
  · simp only [hdatum] at hL ⊢
    exact ((srmeas_continuous_joint k (Pi.single b 1)).measurable.comp measurable_swap).mul hL
  · simp only [hdatum] at hL ⊢
    exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single c 1 : Vec d)).measurable.comp
      (srmeas_joint_response k (Pi.single b 1))).comp measurable_swap).mul hL

/-- The three marked factors are dominated on `D` by one integrable function of the shell. -/
private theorem scprof_dom [NeZero d] (M : ABKModel d) {μ₀ : Measure (ShellField d)}
    (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (l e : Fin d) {s : ℝ} (hs : 0 < s) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) :
    ∃ G : ShellField d → ℝ, Integrable G μ₀ ∧ ∀ᵐ j ∂μ₀, ∀ y ∈ cube (0 : Vec d) 0,
      (∀ a c : Fin d, |j (s⁻¹ • y) a c * soloc_L l e s x j| ≤ G j) ∧
      (∀ b : Fin d, |shellResponseC1 (soloc_datum s b j) y * soloc_L l e s x j| ≤ G j) ∧
      ∀ b c : Fin d,
        |fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y (Pi.single c 1) *
          soloc_L l e s x j| ≤ G j := by
  obtain ⟨G, hG, h⟩ := soloc_moments hlaw l e hs hx 1
  refine ⟨fun j ↦ G j * G j, hG.integrable_mul hG, ?_⟩
  filter_upwards [h] with j hj y hy
  obtain ⟨h0, hL, hpsi, hw⟩ := hj
  have hy1 : ‖y‖ ≤ 1 := by
    rw [soloc_cube, mem_ball_zero_iff] at hy
    linarith
  have key : ∀ t : ℝ, |t| ≤ G j → |t * soloc_L l e s x j| ≤ G j * G j := fun t ht ↦ by
    rw [abs_mul]
    exact mul_le_mul ht hL (abs_nonneg _) h0
  refine ⟨fun a c ↦ key _ ((hw y hy1).1 a c), fun b ↦ key _ (hpsi b y hy).1,
    fun b c ↦ key _ ?_⟩
  refine ((fderiv ℝ (shellResponseC1 (soloc_datum s b j)) y).le_opNorm _).trans ?_
  have h1 : ‖(Pi.single c 1 : Vec d)‖ ≤ 1 := by rw [Pi.norm_single]; simp
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hpsi b y hy).2.1

private theorem scprof_pairLaw (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    {μ₀ : Measure (ShellField d)} (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℤ)
    {k k' : ℕ} (hk : k ≠ k') :
    MeasurePreserving (fun ω ↦ (srlawShell γ m k ω, srlawShell γ m k' ω)) M.P.toMeasure
      (μ₀.prod μ₀) :=
  ⟨(measurable_srlawShell γ m k).prodMk (measurable_srlawShell γ m k'),
    srlaw_indep M hM μ₀ hlaw m hk⟩

/-- The expectation of the term `∫ φ · J_k V_{k'} L_k L_{k'}`. -/
private theorem scprof_term [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) {μ₀ : Measure (ShellField d)}
    (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℤ) {k k' : ℕ} (hk : k ≠ k')
    (e l : Fin d) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) {φ : Vec d → Vec d}
    (hφ : ∀ a, IntegrableOn (fun y ↦ φ y a) (cube (0 : Vec d) 0)) :
    let s : ℝ := ((3 : ℝ) ^ k)⁻¹
    let s' : ℝ := ((3 : ℝ) ^ k')⁻¹
    let T : (ℤ → ShellField d) → ℝ := fun ω ↦ ∫ y in cube (0 : Vec d) 0, ∑ p : Fin d × Fin d,
      φ y p.1 * ((srlawShell γ m k ω (s⁻¹ • y) p.1 p.2 *
          soloc_L l e s x (srlawShell γ m k ω)) *
        (fderiv ℝ (shellResponseC1 (soloc_datum s' e (srlawShell γ m k' ω))) y (Pi.single p.2 1) *
          soloc_L l e s' x (srlawShell γ m k' ω)))
    Integrable T M.P.toMeasure ∧
      IntegrableOn (fun y ↦ φ y ⬝ᵥ
        ((soloc_J μ₀ l e s x y * soloc_W μ₀ l e s' x y) *ᵥ Pi.single e 1))
        (cube (0 : Vec d) 0) ∧
      ∫ ω, T ω ∂M.P.toMeasure = ∫ y in cube (0 : Vec d) 0,
        φ y ⬝ᵥ ((soloc_J μ₀ l e s x y * soloc_W μ₀ l e s' x y) *ᵥ Pi.single e 1) := by
  intro s s' T
  have : IsProbabilityMeasure μ₀ :=
    hlaw ▸ (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hs : 0 < s := by positivity
  have hs' : 0 < s' := by positivity
  have hDo : IsOpen (cube (0 : Vec d) 0) := soloc_cube (d := d) ▸ isOpen_ball
  obtain ⟨G, hG, hGb⟩ := scprof_dom M hlaw l e hs hx
  obtain ⟨H, hH, hHb⟩ := scprof_dom M hlaw l e hs' hx
  have h := scprof_fubini (ρ := volume) hDo.measurableSet (scprof_pairLaw M hM hlaw m hk)
    (h := fun (p : Fin d × Fin d) y ↦ φ y p.1)
    (u := fun p q ↦ q.2 (s⁻¹ • q.1) p.1 p.2 * soloc_L l e s x q.2)
    (v := fun p q ↦ fderiv ℝ (shellResponseC1 (soloc_datum s' e q.2)) q.1 (Pi.single p.2 1) *
      soloc_L l e s' x q.2)
    (fun p ↦ hφ p.1) (fun p ↦ (scprof_measurable k l e hx).1 p.1 p.2)
    (fun p ↦ (scprof_measurable k' l e hx).2.2 e p.2) hG hH
    (hGb.mono fun j hj y hy p ↦ (hj y hy).1 p.1 p.2)
    (hHb.mono fun j hj y hy p ↦ (hj y hy).2.2 e p.2)
  have hae : (fun y ↦ ∑ p : Fin d × Fin d, φ y p.1 *
        ((∫ j, j (s⁻¹ • y) p.1 p.2 * soloc_L l e s x j ∂μ₀) *
          ∫ j, fderiv ℝ (shellResponseC1 (soloc_datum s' e j)) y (Pi.single p.2 1) *
            soloc_L l e s' x j ∂μ₀)) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun y ↦ φ y ⬝ᵥ ((soloc_J μ₀ l e s x y * soloc_W μ₀ l e s' x y) *ᵥ Pi.single e 1) := by
    filter_upwards [ae_restrict_mem hDo.measurableSet] with y hy
    have hW : ∀ c, ∫ j, fderiv ℝ (shellResponseC1 (soloc_datum s' e j)) y (Pi.single c 1) *
        soloc_L l e s' x j ∂μ₀ = soloc_W μ₀ l e s' x y c e := fun c ↦
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).trans
        ((soloc_profiles hlaw l e hs' hx e).2.2 y hy c).symm
    simp only [hW, Fintype.sum_prod_type, mulVec_single_one, dotProduct, col_apply, mul_apply,
      Finset.mul_sum]
    rfl
  exact ⟨h.1, h.2.1.congr hae, h.2.2.trans (integral_congr_ae hae)⟩

/-- (e.second.M) for `A₀₁`: `A₀₁ e = ∇𝓡(J₀ V₁ e + J₁ V₀ e)` paired with `∇𝔥`. -/
theorem scprof_A [NeZero d] (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    {μ₀ : Measure (ShellField d)} (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℤ)
    {k₀ k₁ : ℕ} (hk : k₀ ≠ k₁) (e l : Fin d) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0)
    {𝔥 : Vec d → ℝ} (h𝔥 : ContDiff ℝ (⊤ : ℕ∞) 𝔥) (hc : HasCompactSupport 𝔥)
    (hsupp : tsupport 𝔥 ⊆ cube (0 : Vec d) 0) :
    let J : ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun k ω y ↦
      unitShell γ m k ω ((3 : ℝ) ^ k • y)
    let V : ℕ → (ℤ → ShellField d) → Vec d → Vec d := fun k ω ↦
      shellResponseGrad fun y ↦ J k ω y *ᵥ Pi.single e 1
    let L : ℕ → (ℤ → ShellField d) → ℝ := fun k ω ↦
      fderiv ℝ (shellResponseC1 fun y ↦ J k ω y *ᵥ Pi.single e 1) x (Pi.single l 1)
    let φ : Vec d → Vec d := fun y a ↦ fderiv ℝ 𝔥 y (Pi.single a 1)
    let Z : (ℤ → ShellField d) → ℝ := fun ω ↦ (∫ y in cube (0 : Vec d) 0,
      shellResponseGrad (fun z ↦ J k₀ ω z *ᵥ V k₁ ω z + J k₁ ω z *ᵥ V k₀ ω z) y ⬝ᵥ φ y) *
        L k₀ ω * L k₁ ω
    let s₀ : ℝ := ((3 : ℝ) ^ k₀)⁻¹
    let s₁ : ℝ := ((3 : ℝ) ^ k₁)⁻¹
    Integrable Z M.P.toMeasure ∧
      ∫ ω, Z ω ∂M.P.toMeasure = -∫ y in cube (0 : Vec d) 0, φ y ⬝ᵥ
        ((soloc_J μ₀ l e s₀ x y * soloc_W μ₀ l e s₁ x y +
          soloc_J μ₀ l e s₁ x y * soloc_W μ₀ l e s₀ x y) *ᵥ Pi.single e 1) := by
  intro J V L φ Z s₀ s₁
  have : IsProbabilityMeasure μ₀ :=
    hlaw ▸ (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hDo : IsOpen (cube (0 : Vec d) 0) := soloc_cube (d := d) ▸ isOpen_ball
  set z : H10Function (cube (0 : Vec d) 0) := H10Function.ofContDiff hDo h𝔥 hc hsupp
  have hz : z.grad = φ := rfl
  have hφm : MemLp φ 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    hz ▸ memLp_pi_iff.2 z.gradMemL2
  have hφ : ∀ a, IntegrableOn (fun y ↦ φ y a) (cube (0 : Vec d) 0) := fun a ↦
    (((h𝔥.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) _)).integrableOn
  have hJ : ∀ k ω, ContDiff ℝ 2 (J k ω) := fun k ω ↦ sodir_unitShell_contDiff γ m k ω
  have hmem : ∀ k k' ω, MemLp (fun y ↦ J k ω y *ᵥ V k' ω y) 2
      (volume.restrict (cube (0 : Vec d) 0)) := fun k k' ω ↦
    sopath_memLp_mulVec (hJ k ω) (sodir_memLp_grad _)
  have h01 := scprof_term M hM hlaw m hk e l hx hφ
  have h10 := scprof_term M hM hlaw m hk.symm e l hx hφ
  set T : ℕ → ℕ → (ℤ → ShellField d) → ℝ := fun k k' ω ↦
    (∫ y in cube (0 : Vec d) 0, vecDot (J k ω y *ᵥ V k' ω y) (φ y)) * (L k ω * L k' ω) with hT
  have hTeq : ∀ k k' ω, (∫ y in cube (0 : Vec d) 0, ∑ p : Fin d × Fin d,
      φ y p.1 * ((srlawShell γ m k ω (((3 : ℝ) ^ k)⁻¹⁻¹ • y) p.1 p.2 *
          soloc_L l e ((3 : ℝ) ^ k)⁻¹ x (srlawShell γ m k ω)) *
        (fderiv ℝ (shellResponseC1 (soloc_datum ((3 : ℝ) ^ k')⁻¹ e (srlawShell γ m k' ω))) y
            (Pi.single p.2 1) *
          soloc_L l e ((3 : ℝ) ^ k')⁻¹ x (srlawShell γ m k' ω)))) = T k k' ω := by
    intro k k' ω
    have hL : ∀ n, L n ω = soloc_L l e ((3 : ℝ) ^ n)⁻¹ x (srlawShell γ m n ω) := fun n ↦ by
      simp only [L, J, soloc_L, scprof_response]
    simp only [hT, hL]
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [srone_grad_ae (hJ k' ω) (Pi.single e 1)] with y hy
    have hV : V k' ω y = fun c ↦ fderiv ℝ
        (shellResponseC1 (soloc_datum ((3 : ℝ) ^ k')⁻¹ e (srlawShell γ m k' ω))) y
        (Pi.single c 1) := by
      rw [← scprof_response]
      exact hy.symm
    simp only [hV, vecDot, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul, inv_inv,
      srlawShell_apply, J]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  simp only [hTeq] at h01 h10
  have hZ : Z = fun ω ↦ -(T k₀ k₁ ω + T k₁ k₀ ω) := by
    funext ω
    have hp : ∫ y in cube (0 : Vec d) 0,
        shellResponseGrad (fun z ↦ J k₀ ω z *ᵥ V k₁ ω z + J k₁ ω z *ᵥ V k₀ ω z) y ⬝ᵥ φ y =
        -∫ y in cube (0 : Vec d) 0,
          vecDot (J k₀ ω y *ᵥ V k₁ ω y + J k₁ ω y *ᵥ V k₀ ω y) (φ y) :=
      hz ▸ sodir_proj ((hmem k₀ k₁ ω).add (hmem k₁ k₀ ω)) z
    have hadd : ∫ y in cube (0 : Vec d) 0,
        vecDot (J k₀ ω y *ᵥ V k₁ ω y + J k₁ ω y *ᵥ V k₀ ω y) (φ y) =
        (∫ y in cube (0 : Vec d) 0, vecDot (J k₀ ω y *ᵥ V k₁ ω y) (φ y)) +
          ∫ y in cube (0 : Vec d) 0, vecDot (J k₁ ω y *ᵥ V k₀ ω y) (φ y) := by
      rw [← integral_add (sodir_integrable_vecDot (hmem k₀ k₁ ω) hφm)
        (sodir_integrable_vecDot (hmem k₁ k₀ ω) hφm)]
      simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [Z, hT, hp, hadd]
    ring
  rw [hZ]
  refine ⟨(h01.1.add h10.1).neg, ?_⟩
  rw [integral_neg, integral_add h01.1 h10.1, h01.2.2, h10.2.2, ← integral_add h01.2.1 h10.2.1]
  simp only [add_mulVec, dotProduct_add, s₀, s₁]

/-- (e.second.M) for `C₀₁`, `C₁₀`: `C_{ij} e = ∇(ψ_j · ∇v_{i,e})` paired with `∇𝔥`, written as
`-∫_D (ψ_j · ∇v_{i,e}) g` with `g = Δ𝔥`. -/
theorem scprof_C [NeZero d] (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    {μ₀ : Measure (ShellField d)} (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℤ)
    {i j : ℕ} (hij : i ≠ j) (e l : Fin d) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0)
    {g : Vec d → ℝ} (hg : Continuous g) :
    let J : ℕ → (ℤ → ShellField d) → Vec d → Mat d := fun k ω y ↦
      unitShell γ m k ω ((3 : ℝ) ^ k • y)
    let L : ℕ → (ℤ → ShellField d) → ℝ := fun k ω ↦
      fderiv ℝ (shellResponseC1 fun y ↦ J k ω y *ᵥ Pi.single e 1) x (Pi.single l 1)
    let Z : (ℤ → ShellField d) → ℝ := fun ω ↦ (-∫ y in cube (0 : Vec d) 0,
      compositionPotential (J i ω) (J j ω) (Pi.single e 1) y * g y) * L i ω * L j ω
    let sᵢ : ℝ := ((3 : ℝ) ^ i)⁻¹
    let sⱼ : ℝ := ((3 : ℝ) ^ j)⁻¹
    Integrable Z M.P.toMeasure ∧
      ∫ ω, Z ω ∂M.P.toMeasure = -∫ y in cube (0 : Vec d) 0,
        g y * (soloc_U μ₀ l e sⱼ x y ⬝ᵥ (soloc_W μ₀ l e sᵢ x y *ᵥ Pi.single e 1)) := by
  intro J L Z sᵢ sⱼ
  have : IsProbabilityMeasure μ₀ :=
    hlaw ▸ (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).2 inferInstance
  have hsᵢ : 0 < sᵢ := by positivity
  have hsⱼ : 0 < sⱼ := by positivity
  have hDo : IsOpen (cube (0 : Vec d) 0) := soloc_cube (d := d) ▸ isOpen_ball
  have hgD : IntegrableOn g (cube (0 : Vec d) 0) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec d) (1 / 2))).mono_set
      (soloc_cube (d := d) ▸ ball_subset_closedBall)
  obtain ⟨G, hG, hGb⟩ := scprof_dom M hlaw l e hsⱼ hx
  obtain ⟨H, hH, hHb⟩ := scprof_dom M hlaw l e hsᵢ hx
  have h := scprof_fubini (ρ := volume) hDo.measurableSet (scprof_pairLaw M hM hlaw m hij.symm)
    (h := fun (_ : Fin d) y ↦ g y)
    (u := fun a q ↦ shellResponseC1 (soloc_datum sⱼ a q.2) q.1 * soloc_L l e sⱼ x q.2)
    (v := fun a q ↦ fderiv ℝ (shellResponseC1 (soloc_datum sᵢ e q.2)) q.1 (Pi.single a 1) *
      soloc_L l e sᵢ x q.2)
    (fun _ ↦ hgD) (fun a ↦ (scprof_measurable j l e hx).2.1 a)
    (fun a ↦ (scprof_measurable i l e hx).2.2 e a) hG hH
    (hGb.mono fun _ hj y hy a ↦ (hj y hy).2.1 a)
    (hHb.mono fun _ hj y hy a ↦ (hj y hy).2.2 e a)
  have hL : ∀ n ω, L n ω = soloc_L l e ((3 : ℝ) ^ n)⁻¹ x (srlawShell γ m n ω) := fun n ω ↦ by
    simp only [L, J, soloc_L, scprof_response]
  have hZ : Z = fun ω ↦ -∫ y in cube (0 : Vec d) 0, ∑ a : Fin d, g y *
      ((shellResponseC1 (soloc_datum sⱼ a (srlawShell γ m j ω)) y *
          soloc_L l e sⱼ x (srlawShell γ m j ω)) *
        (fderiv ℝ (shellResponseC1 (soloc_datum sᵢ e (srlawShell γ m i ω))) y (Pi.single a 1) *
          soloc_L l e sᵢ x (srlawShell γ m i ω))) := by
    funext ω
    simp only [Z, hL, neg_mul, ← integral_mul_const, compositionPotential, shellPotential, J,
      scprof_response, sᵢ, sⱼ, Finset.sum_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      Finset.sum_congr rfl fun a _ ↦ by ring)
  rw [hZ]
  refine ⟨h.1.neg, ?_⟩
  rw [integral_neg, h.2.2]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem hDo.measurableSet] with y hy
  have hW : ∀ a, ∫ n, fderiv ℝ (shellResponseC1 (soloc_datum sᵢ e n)) y (Pi.single a 1) *
      soloc_L l e sᵢ x n ∂μ₀ = soloc_W μ₀ l e sᵢ x y a e := fun a ↦
    (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).trans
      ((soloc_profiles hlaw l e hsᵢ hx e).2.2 y hy a).symm
  simp only [hW, mulVec_single_one, dotProduct, col_apply, Finset.mul_sum]
  rfl

end

end IntermittentField
