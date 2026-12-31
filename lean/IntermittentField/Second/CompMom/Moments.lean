module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsSingleShellMap
public import IntermittentField.Second.Meas.Basic
import IntermittentField.Second.CompMom.Basic
import IntermittentField.Second.Law.Basic
import IntermittentField.Second.Law.Moments
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # Single-shell maps: moments, the good event, the modulus in probability

`sections/10-second.tex:79-83`. Along models whose zero shell has the fixed law `μ₀`:
`‖ψ^{[k]}‖_{C¹(K)}` has moments of every order, uniformly in `N` (`sbmom_psi_moment`); for a
single-shell map `Φ`, `‖γ_N^{−1/2}(Φ − id)‖_{C¹(K)}` has moments of every order for all large `N`
(`sbmom_disp_moment`), `ℙ[sup_K |Φ − id| > η] ≤ C γ_N^{r/2}` (`sbmom_good`), and the modulus of
continuity of `Dψ^{[k]}` on `K` tends to `0` in probability and in every `L^r`, uniformly in `N`
(`sbmom_modulus`, `sbmom_modulus_moment`).
-/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The law of `ψ^{[k]}` does not depend on the model: it is the image of `μ₀`. -/
private theorem sbmom_lintegral_shell (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    {μ₀ : Measure (ShellField d)} (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℤ) (k : ℕ)
    {F : ShellField d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (srlawShell γ m k ω) ∂M.P.toMeasure = ∫⁻ G, F G ∂μ₀ := by
  rw [← srlaw_map M hM μ₀ hlaw m k, lintegral_map hF (measurable_srlawShell γ m k)]

omit [NeZero d] in
private theorem sbmom_unitShell_eq (γ : ℝ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d) :
    (fun y ↦ unitShell γ m k ω ((3 : ℝ) ^ k • y)) =
      fun y ↦ srlawShell γ m k ω ((3 : ℝ) ^ k • y) :=
  funext fun _ ↦ (srlawShell_apply _ _ _ _ _).symm

/-- **Moments of `ψ^{[k]}` in `C¹(K)`**, uniformly in `N`. -/
theorem sbmom_psi_moment (M : ℕ → ABKModel d) (γ : ℕ → ℝ) {cstar : ℝ}
    (hM : ∀ N, IsShellModel (M N) (γ N) cstar) (μ₀ : Measure (ShellField d))
    (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℕ → ℤ) (k : ℕ)
    {K : Set (Vec d)} (_hK : IsCompact K) (hKD : K ⊆ cube (0 : Vec d) 0) {r : ℝ} (hr : 1 ≤ r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N, ∫⁻ ω, c1NormOn K (shellPotential fun y ↦
      unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y)) ^ r ∂(M N).P.toMeasure ≤ C := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hF : Measurable fun G : ShellField d ↦
      c1NormOn K (shellPotential fun y ↦ G ((3 : ℝ) ^ k • y)) ^ r :=
    (sbmom_measurable_c1Norm_shell measurable_id k hKD).pow_const r
  refine ⟨∫⁻ G, c1NormOn K (shellPotential fun y ↦ (G : Vec d → Matrix (Fin d) (Fin d) ℝ)
      ((3 : ℝ) ^ k • y)) ^ r ∂μ₀, ?_, fun N ↦ ?_⟩
  swap
  · simp only [sbmom_unitShell_eq]
    exact (sbmom_lintegral_shell (M N) (hM N) (hlaw N) (m N) k hF).le
  have hle (G : ShellField d) : c1NormOn K (shellPotential fun y ↦ G ((3 : ℝ) ^ k • y)) ≤
      2 * ⨆ x ∈ cube (0 : Vec d) 0, ‖shellPotential (fun y ↦ G ((3 : ℝ) ^ k • y)) x‖ₑ +
        ‖fderiv ℝ (shellPotential fun y ↦ G ((3 : ℝ) ^ k • y)) x‖ₑ := by
    rw [c1NormOn, two_mul]
    refine add_le_add (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
    · exact le_self_add.trans (le_iSup₂ (f := fun x (_ : x ∈ cube (0 : Vec d) 0) ↦
        ‖shellPotential (fun y ↦ G ((3 : ℝ) ^ k • y)) x‖ₑ +
        ‖fderiv ℝ (shellPotential fun y ↦ G ((3 : ℝ) ^ k • y)) x‖ₑ) x (hKD hx))
    · exact le_add_self.trans (le_iSup₂ (f := fun x (_ : x ∈ cube (0 : Vec d) 0) ↦
        ‖shellPotential (fun y ↦ G ((3 : ℝ) ^ k • y)) x‖ₑ +
        ‖fderiv ℝ (shellPotential fun y ↦ G ((3 : ℝ) ^ k • y)) x‖ₑ) x (hKD hx))
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun G ↦
    (ENNReal.rpow_le_rpow (hle G) hr0).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hr0))
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0 ENNReal.ofNat_ne_top)]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0 ENNReal.ofNat_ne_top)
    (srlaw_moment μ₀ (M 0) (hM 0) (hlaw 0) k r hr).ne

omit [NeZero d] in
/-- `‖f‖_{C¹(K)} ≤ ‖f − c g‖_{C¹(K)} + |c| ‖g‖_{C¹(K)}` for maps differentiable on `K`. -/
private theorem sbmom_c1NormOn_le {f g : Vec d → Vec d} (c : ℝ) {K : Set (Vec d)}
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x) (hg : ∀ x ∈ K, DifferentiableAt ℝ g x) :
    c1NormOn K f ≤ c1NormOn K (fun x ↦ f x - c • g x) + ‖c‖ₑ * c1NormOn K g := by
  have h {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : Vec d → E)
      (huv : ∀ x ∈ K, u x = (u x - c • v x) + c • v x) :
      (⨆ x ∈ K, ‖u x‖ₑ) ≤ (⨆ x ∈ K, ‖u x - c • v x‖ₑ) + ‖c‖ₑ * ⨆ x ∈ K, ‖v x‖ₑ := by
    refine iSup₂_le fun x hx ↦ ?_
    conv_lhs => rw [huv x hx]
    refine (enorm_add_le _ _).trans (add_le_add
      (le_iSup₂ (f := fun x (_ : x ∈ K) ↦ ‖u x - c • v x‖ₑ) x hx) ?_)
    rw [enorm_smul]
    exact mul_le_mul_right (le_iSup₂ (f := fun x (_ : x ∈ K) ↦ ‖v x‖ₑ) x hx) _
  have hd : ∀ x ∈ K, fderiv ℝ (fun x ↦ f x - c • g x) x = fderiv ℝ f x - c • fderiv ℝ g x := by
    intro x hx
    rw [fderiv_fun_sub (hf x hx) ((hg x hx).fun_const_smul c), fderiv_fun_const_smul (hg x hx)]
  have h1 := h f g fun x _ ↦ (sub_add_cancel _ _).symm
  have h2 := h (fderiv ℝ f) (fderiv ℝ g) fun x _ ↦ (sub_add_cancel _ _).symm
  rw [← iSup_congr fun x ↦ iSup_congr fun hx ↦ congrArg (‖·‖ₑ) (hd x hx)] at h2
  rw [c1NormOn, c1NormOn, c1NormOn, mul_add]
  exact (add_le_add h1 h2).trans_eq (add_add_add_comm _ _ _ _)

omit [NeZero d] in
/-- `ω_{Df, K}(δ) ≤ 2 ‖f‖_{C¹(K)}`. -/
theorem sbmom_modulus_le_c1Norm (K : Set (Vec d)) (f : Vec d → Vec d) (δ : ℝ) :
    srmeasModulus K f δ ≤ 2 * c1NormOn K f := by
  rw [two_mul]
  refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun _ ↦ enorm_sub_le.trans ?_
  exact add_le_add
    ((le_iSup₂ (f := fun z (_ : z ∈ K) ↦ ‖fderiv ℝ f z‖ₑ) x hx).trans le_add_self)
    ((le_iSup₂ (f := fun z (_ : z ∈ K) ↦ ‖fderiv ℝ f z‖ₑ) y hy).trans le_add_self)

variable (M : ℕ → ABKModel d) (γ : ℕ → ℝ) {cstar : ℝ} (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
  (μ₀ : Measure (ShellField d)) (hlaw : ∀ N, (M N).P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
  (m : ℕ → ℤ) (k : ℕ) {c₀ : ℝ} {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {Φ : ℕ → Bool → (ℤ → ShellField d) → Ω' → Vec d → Vec d}

include hM hlaw

/-- **`‖γ_N^{−1/2}(Φ^± − id)‖_{C¹(K)}` is bounded in every `L^r`** (10:79), for all large `N`. -/
theorem sbmom_disp_moment (hΦ : IsSingleShellMap M γ m k c₀ Q Φ) {K : Set (Vec d)}
    (hK : IsCompact K) (hKD : K ⊆ cube (0 : Vec d) 0) {r : ℝ} (hr : 1 ≤ r) (b : Bool) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ N in atTop,
      ∫⁻ q, c1NormOn K (fun x ↦ (γ N) ^ (-(1 / 2 : ℝ)) • (Φ N b q.1 q.2 x - x)) ^ r
        ∂((M N).P.toMeasure.prod Q) ≤ C := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hD : IsOpen (cube (0 : Vec d) 0) := (cube_isDomain (0 : Vec d) 0).1
  obtain ⟨Cψ, hCψ, hψ⟩ := sbmom_psi_moment M γ hM μ₀ hlaw m k hK hKD hr
  set c : ℝ := if b then c₀ else -c₀
  refine ⟨2 ^ (r - 1) * (1 + ‖c‖ₑ ^ r * Cψ), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hr) ENNReal.ofNat_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hr0 enorm_ne_top) hCψ⟩), ?_⟩
  filter_upwards [(hΦ.2.2.2.2 K hK hKD r hr b).eventually_le_const zero_lt_one] with N hN
  have herr := (sbmom_measurable_err hΦ N b (γ N ^ (-(1 / 2 : ℝ))) c hKD).pow_const r
  set E := fun q : (ℤ → ShellField d) × Ω' ↦ c1NormOn K (fun x ↦
    γ N ^ (-(1 / 2 : ℝ)) • (Φ N b q.1 q.2 x - x) -
      c • shellPotential (fun y ↦ unitShell (γ N) (m N) k q.1 ((3 : ℝ) ^ k • y)) x)
  set P := fun ω : ℤ → ShellField d ↦
    c1NormOn K (shellPotential fun y ↦ unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y)) with hP
  have hpt (q : (ℤ → ShellField d) × Ω') :
      c1NormOn K (fun x ↦ γ N ^ (-(1 / 2 : ℝ)) • (Φ N b q.1 q.2 x - x)) ^ r ≤
        2 ^ (r - 1) * (E q ^ r + ‖c‖ₑ ^ r * P q.1 ^ r) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0]
    refine le_trans (ENNReal.rpow_le_rpow ?_ hr0) (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr)
    refine sbmom_c1NormOn_le c (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · exact ((((hΦ.2.2.2.1 N b q.1 q.2).contDiffAt (hD.mem_nhds (hKD hx))).differentiableAt
        one_ne_zero).sub differentiableAt_id).fun_const_smul _
    · rw [sbmom_unitShell_eq]
      exact ((srmeas_contDiffOn_potential ((srlawShell (γ N) (m N) k q.1).contDiff_two.comp
        (contDiff_const_smul _))).contDiffAt (hD.mem_nhds (hKD hx))).differentiableAt one_ne_zero
  have hPm : Measurable fun q : (ℤ → ShellField d) × Ω' ↦ P q.1 ^ r := by
    simp only [hP, sbmom_unitShell_eq]
    exact ((sbmom_measurable_c1Norm_shell (measurable_srlawShell (γ N) (m N) k) k hKD).comp
      measurable_fst).pow_const r
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hr) ENNReal.ofNat_ne_top),
    lintegral_add_left herr,
    lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0 enorm_ne_top)]
  refine mul_le_mul_right (add_le_add hN (mul_le_mul_right ?_ _)) _
  have hPm' : Measurable fun ω : ℤ → ShellField d ↦ P ω ^ r := by
    simp only [hP, sbmom_unitShell_eq]
    exact (sbmom_measurable_c1Norm_shell (measurable_srlawShell (γ N) (m N) k) k hKD).pow_const r
  exact (measurePreserving_fst.lintegral_comp hPm').trans_le (hψ N)

/-- **The good event** (10:79): `ℙ[sup_K |Φ^± − id| > η] ≤ C γ_N^{r/2}` for all large `N`. -/
theorem sbmom_good (hγ : ∀ N, 0 < γ N) (hΦ : IsSingleShellMap M γ m k c₀ Q Φ) {K : Set (Vec d)}
    (hK : IsCompact K) (hKD : K ⊆ cube (0 : Vec d) 0) {r : ℝ} (hr : 1 ≤ r) (b : Bool) {η : ℝ}
    (hη : 0 < η) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ N in atTop,
      ((M N).P.toMeasure.prod Q) {q | ENNReal.ofReal η < ⨆ x ∈ K, ‖Φ N b q.1 q.2 x - x‖ₑ} ≤
        C * ENNReal.ofReal (γ N ^ (r / 2)) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  obtain ⟨C, hC, h⟩ := sbmom_disp_moment M γ hM μ₀ hlaw m k hΦ hK hKD hr b
  refine ⟨C * ENNReal.ofReal (η ^ r)⁻¹, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [h] with N hN
  set s : ℝ := γ N ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos (hγ N) _
  have ha : γ N ^ (-(1 / 2 : ℝ)) = s⁻¹ := Real.rpow_neg (hγ N).le _
  set f := fun q : (ℤ → ShellField d) × Ω' ↦
    c1NormOn K (fun x ↦ γ N ^ (-(1 / 2 : ℝ)) • (Φ N b q.1 q.2 x - x)) ^ r
  have hfm : Measurable f := by
    have := (sbmom_measurable_err hΦ N b (γ N ^ (-(1 / 2 : ℝ))) 0 hKD).pow_const r
    simpa only [zero_smul, sub_zero] using this
  have hsub : {q : (ℤ → ShellField d) × Ω' | ENNReal.ofReal η < ⨆ x ∈ K, ‖Φ N b q.1 q.2 x - x‖ₑ} ⊆
      {q | ENNReal.ofReal (η / s) ^ r ≤ f q} := fun q hq ↦ by
    refine ENNReal.rpow_le_rpow ?_ hr0.le
    have hle : (⨆ x ∈ K, ‖Φ N b q.1 q.2 x - x‖ₑ) ≤ ENNReal.ofReal s *
        c1NormOn K (fun x ↦ γ N ^ (-(1 / 2 : ℝ)) • (Φ N b q.1 q.2 x - x)) := by
      refine iSup₂_le fun x hx ↦ ?_
      have e : Φ N b q.1 q.2 x - x = s • (γ N ^ (-(1 / 2 : ℝ)) • (Φ N b q.1 q.2 x - x)) := by
        rw [ha, smul_inv_smul₀ hs0.ne']
      conv_lhs => rw [e]
      rw [enorm_smul, Real.enorm_of_nonneg hs0.le]
      refine mul_le_mul_right (le_trans ?_ le_self_add) _
      exact le_iSup₂ (f := fun x (_ : x ∈ K) ↦
        ‖γ N ^ (-(1 / 2 : ℝ)) • (Φ N b q.1 q.2 x - x)‖ₑ) x hx
    rw [ENNReal.ofReal_div_of_pos hs0]
    exact ENNReal.div_le_of_le_mul' (hq.le.trans hle)
  have hpos : 0 < (η / s) ^ r := Real.rpow_pos_of_pos (div_pos hη hs0) _
  have e : (ENNReal.ofReal (η / s) ^ r)⁻¹ =
      ENNReal.ofReal (η ^ r)⁻¹ * ENNReal.ofReal (γ N ^ (r / 2)) := by
    rw [ENNReal.ofReal_rpow_of_pos (div_pos hη hs0), ← ENNReal.ofReal_inv_of_pos hpos,
      ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg hη.le _)),
      Real.div_rpow hη.le hs0.le, inv_div, hs, ← Real.rpow_mul (hγ N).le, one_div_mul_eq_div,
      div_eq_inv_mul]
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hfm.aemeasurable ?_ ?_).trans ?_)
  · rw [ENNReal.ofReal_rpow_of_pos (div_pos hη hs0)]
    exact (ENNReal.ofReal_pos.2 hpos).ne'
  · exact ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top
  rw [div_eq_mul_inv, e, mul_assoc]
  exact mul_le_mul_left hN _

/-- **The modulus of `Dψ^{[k]}` in probability** (10:83): for every `ε > 0`,
`sup_N ℙ_N[ω_{Dψ^{[k]}, K}(δ) > ε] → 0` as `δ → 0`. -/
theorem sbmom_modulus {K : Set (Vec d)} (hK : IsCompact K) (hKD : K ⊆ cube (0 : Vec d) 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun δ : ℝ ↦ ⨆ N, (M N).P.toMeasure {ω | ε < srmeasModulus K
      (shellPotential fun y ↦ unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y)) δ}) (𝓝 0) (𝓝 0) := by
  set A : ℝ → Set (ShellField d) := fun δ ↦
    {G | ε < srmeasModulus K (shellPotential fun y ↦ G ((3 : ℝ) ^ k • y)) δ}
  have hAm (δ : ℝ) : MeasurableSet (A δ) :=
    measurableSet_lt measurable_const (srmeas_modulus k hKD δ)
  have : IsProbabilityMeasure μ₀ := hlaw 0 ▸ (Measure.isProbabilityMeasure_map_iff
    (ShellField.measurable_shellCoordinate 0).aemeasurable).2 inferInstance
  have h0 : Tendsto (fun δ ↦ μ₀ (A δ)) (𝓝 0) (𝓝 0) := by
    rw [← measure_empty (μ := μ₀)]
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _ MeasurableSet.empty hAm
      (Eventually.of_forall fun G ↦ ?_)
    filter_upwards [(srmeas_modulus_tendsto (G.contDiff_two.comp (contDiff_const_smul ((3 : ℝ) ^ k))) hK hKD
      ).eventually_lt_const hε] with δ hδ
    exact iff_of_false (not_lt.2 hδ.le) (notMem_empty G)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun δ ↦ iSup_le fun N ↦ le_of_eq ?_
  simp only [sbmom_unitShell_eq]
  rw [← srlaw_map (M N) (hM N) μ₀ (hlaw N) (m N) k,
    Measure.map_apply (measurable_srlawShell _ _ _) (hAm δ)]
  rfl

/-- **The modulus of `Dψ^{[k]}` in `L^r`** (10:83), uniformly in `N`:
`sup_N E_N[ω_{Dψ^{[k]}, K}(δ)^r] → 0` as `δ → 0`. -/
theorem sbmom_modulus_moment {K : Set (Vec d)} (hK : IsCompact K) (hKD : K ⊆ cube (0 : Vec d) 0)
    {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun δ : ℝ ↦ ⨆ N, ∫⁻ ω, srmeasModulus K
      (shellPotential fun y ↦ unitShell (γ N) (m N) k ω ((3 : ℝ) ^ k • y)) δ ^ r
        ∂(M N).P.toMeasure) (𝓝 0) (𝓝 0) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  set ψ := fun G : ShellField d ↦ shellPotential fun y ↦ G ((3 : ℝ) ^ k • y) with hψ
  have hFm (δ : ℝ) : Measurable fun G ↦ srmeasModulus K (ψ G) δ ^ r :=
    (srmeas_modulus k hKD δ).pow_const r
  have hfin : ∫⁻ G, (2 * c1NormOn K (ψ G)) ^ r ∂μ₀ ≠ ⊤ := by
    obtain ⟨C, hC, h⟩ := sbmom_psi_moment M γ hM μ₀ hlaw m k hK hKD hr
    have h0 := h 0
    simp only [sbmom_unitShell_eq] at h0
    rw [sbmom_lintegral_shell (M 0) (hM 0) (hlaw 0) (m 0) k
      (F := fun G ↦ c1NormOn K (ψ G) ^ r)
      ((sbmom_measurable_c1Norm_shell measurable_id k hKD).pow_const r)] at h0
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofNat_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofNat_ne_top)
      (ne_top_of_le_ne_top hC h0)
  have h0 : Tendsto (fun δ ↦ ∫⁻ G, srmeasModulus K (ψ G) δ ^ r ∂μ₀) (𝓝 0)
      (𝓝 (∫⁻ _, 0 ∂μ₀)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence _ (Eventually.of_forall hFm)
      (Eventually.of_forall fun δ ↦ Eventually.of_forall fun G ↦
        ENNReal.rpow_le_rpow (sbmom_modulus_le_c1Norm _ _ _) hr0.le) hfin
        (Eventually.of_forall fun G ↦ ?_)
    have h := (srmeas_modulus_tendsto (G.contDiff_two.comp
      (contDiff_const_smul ((3 : ℝ) ^ k))) hK hKD).ennrpow_const r
    rwa [ENNReal.zero_rpow_of_pos hr0] at h
  rw [lintegral_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun δ ↦ iSup_le fun N ↦ ?_
  simp only [sbmom_unitShell_eq]
  exact (sbmom_lintegral_shell (M N) (hM N) (hlaw N) (m N) k (hFm δ)).le

end

end IntermittentField
