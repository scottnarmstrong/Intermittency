module

public import AnomalousScaling.FirstOrder.OneShell12.CellCentering
import AnomalousScaling.Prelim.Shell.Concentration
import AnomalousScaling.TwoLevel.B12.ShellCentering
import Mathlib.MeasureTheory.Integral.Prod

/-! # Concentration of the partition-cell sum

The conditioning and finite-range concentration step of AZ 13:308, before estimating the
square sum of the cell masses by the oscillations of the solution.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

private theorem psi2Norm_partition_copy_law {Ω Ω' T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace T]
    {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → T} {Y : Ω' → T}
    (hX : Measurable X) (hY : Measurable Y) (hlaw : μ.map X = ν.map Y)
    {f : T → ℝ} (hf : Measurable f) :
    psi2Norm (f ∘ X) μ = psi2Norm (f ∘ Y) ν := by
  have he (t : ℝ) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (‖(f ∘ X) ω‖ ^ 2 / t ^ 2)) ∂μ =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (‖(f ∘ Y) ω‖ ^ 2 / t ^ 2)) ∂ν := by
    let H (z : T) := ENNReal.ofReal (Real.exp (‖f z‖ ^ 2 / t ^ 2))
    have hH : Measurable H := (((hf.norm.pow_const 2).div_const _).exp).ennreal_ofReal
    change ∫⁻ ω, H (X ω) ∂μ = ∫⁻ ω, H (Y ω) ∂ν
    rw [← lintegral_map hH hX, hlaw, lintegral_map hH hY]
  unfold psi2Norm
  simp_rw [he]

private theorem psi2Norm_partition_sum (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (i : Fin d) (s : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Set (Vec d))
        (F : (Fin d → ℤ) → Vec d → ℝ),
        (∀ y ∈ s, MeasurableSet (A y)) →
        (∀ y ∈ s, A y ⊆ cube (latticePt k y) (k + 1)) →
        (∀ y ∈ s, Measurable (F y)) → (∀ y ∈ s, IntegrableOn (F y) (A y)) →
        psi2Norm (fun ω : ℤ → ShellField d ↦ ∑ y ∈ s, ∫ x in A y,
          F y x * partitionShell (ω k) k y x i) M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ)) *
            √(∑ y ∈ s, (∫ x in A y, |F y x|) ^ 2)) := by
  obtain ⟨C₀, hC₀, H₀⟩ := Prelim.Shell.exists_psi2Norm_latticeShellSum d
  obtain ⟨C₁, hC₁, H₁⟩ := exists_psi2Norm_partition_cell d
  refine ⟨C₀ * C₁, mul_pos hC₀ hC₁, ?_⟩
  intro M γ cstar hM k i s A F hA hsub hF hFi
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let X (y : Fin d → ℤ) (j : ShellField d) :=
    ∫ x in A y, F y x * partitionShell j k y x i
  let Y (y : Fin d → ℤ) (ω : ℤ → ShellField d) := X y (ω k) • e
  let B := C₁ * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let a (y : Fin d → ℤ) := B * ∫ x in A y, |F y x|
  have he : ‖e‖ = 1 := by simp [e]
  have hY (y : Fin d → ℤ) (hy : y ∈ s) :
      Measurable[MeasurableSpace.comap (fun (ω : ℤ → ShellField d)
        (x : cube (latticePt k y) (k + 1)) ↦ ω k x) inferInstance] (Y y) := by
    let U := cube (latticePt k y) (k + 1)
    have hU := cube_isDomain (latticePt k y) (k + 1)
    have hfin : volume (A y) ≠ ∞ :=
      ((measure_mono (hsub y hy)).trans_lt hU.2.1.measure_lt_top).ne
    have hm := measurable_partition_cell_integral_local k y i hU.1 (hA y hy)
      hfin (hsub y hy) (hF y hy)
    let R (j : ShellField d) (x : U) := j x
    let J := MeasurableSpace.comap R inferInstance
    let K (ω : ℤ → ShellField d) := ω k
    have hK : Measurable[J.comap K, J] K := comap_measurable K
    have hX : Measurable[J] (X y) := hm
    have h : Measurable[J.comap K] (Y y) := (hX.comp hK).smul_const e
    have hc : J.comap K = MeasurableSpace.comap (R ∘ K) inferInstance :=
      MeasurableSpace.comap_comp
    rw [hc] at h
    exact h
  have hzero (y : Fin d → ℤ) (hy : y ∈ s) : ∫ ω, Y y ω ∂M.P.toMeasure = 0 := by
    change (∫ ω : ℤ → ShellField d, X y (ω k) • e ∂M.P.toMeasure) = 0
    as_aux_lemma =>
      have hm : StronglyMeasurable (X y) := by
        let F₀ (p : Unit × Vec d) : ℝ := F y p.2
        have hF₀ : Measurable F₀ := (hF y hy).comp measurable_snd
        have hh := stronglyMeasurable_partition_cell_integral k y i (A y) (F := F₀) hF₀
        let T : ShellField d → Unit × ShellField d := fun j ↦ ((), j)
        have hT : Measurable T := measurable_prodMk_left
        have ht := hh.comp_measurable hT
        exact ht
      have hodd (j : ShellField d) : X y (ShellField.negate j) = -X y j := by
        simp only [X, partitionShell_negate, Pi.neg_apply, mul_neg, integral_neg]
      let V (j : ShellField d) := X y j • e
      have hV : StronglyMeasurable V := hm.smul_const e
      refine integral_of_odd_shell_eq_zero M k hV fun j ↦ ?_
      change X y (ShellField.negate j) • e = -(X y j • e)
      rw [hodd, neg_smul]
  have ha (y : Fin d → ℤ) (hy : y ∈ s) :
      0 ≤ a y ∧ psi2Norm (Y y) M.P.toMeasure ≤ ENNReal.ofReal (a y) := by
    refine ⟨mul_nonneg hB (integral_nonneg fun _ ↦ abs_nonneg _), ?_⟩
    refine (psi2Norm_congr_norm_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_le
      (H₁ M k (measurable_pi_apply k) rfl y i _ (hA y hy) (hsub y hy) (hFi y hy))
    rw [show Y y ω = X y (ω k) • e from rfl, norm_smul, he, mul_one]
  have h := H₀ M γ cstar hM k s Y a hY hzero ha
  have heq : psi2Norm (fun ω : ℤ → ShellField d ↦ ∑ y ∈ s, X y (ω k)) M.P.toMeasure =
      psi2Norm (fun ω : ℤ → ShellField d ↦ ∑ y ∈ s, Y y ω) M.P.toMeasure := by
    refine psi2Norm_congr_norm_ae (.of_forall fun ω ↦ ?_)
    change _ = ‖∑ y ∈ s, X y (ω k) • e‖
    rw [← Finset.sum_smul, norm_smul, he, mul_one]
  rw [heq]
  refine h.trans_eq ?_
  simp only [a, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
  congr 1
  dsimp only [B]
  ring

/-- A sum of partition cell integrals has a conditional sub-Gaussian bound proportional to the
quadratic sum of the masses of their scalar factors. -/
theorem exists_condPsi2Le_partition_sum (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}, G ≤ mΩ →
      ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) {K : Ω → ShellField d}, Measurable[mΩ] K →
        @Indep Ω G (MeasurableSpace.comap K inferInstance) mΩ μ →
        @Measure.map Ω (ShellField d) mΩ _ K μ =
          M.P.toMeasure.map (fun ω : ℤ → ShellField d ↦ ω k) →
        ∀ (i : Fin d) (s : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Set (Vec d))
          (F : (Fin d → ℤ) → Ω × Vec d → ℝ),
          (∀ y ∈ s, MeasurableSet (A y)) →
          (∀ y ∈ s, A y ⊆ cube (latticePt k y) (k + 1)) →
          (∀ y ∈ s, Measurable[G.prod inferInstance] (F y)) →
          (∀ ω y, y ∈ s → IntegrableOn (fun x ↦ F y (ω, x)) (A y)) →
          @CondPsi2Le Ω ℝ _
            (fun ω ↦ ∑ y ∈ s, ∫ x in A y, F y (ω, x) * partitionShell (K ω) k y x i)
            (fun ω ↦ C * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ)) *
              √(∑ y ∈ s, (∫ x in A y, |F y (ω, x)|) ^ 2)) G mΩ μ := by
  obtain ⟨C, hC, HC⟩ := psi2Norm_partition_sum d
  refine ⟨C, hC, ?_⟩
  intro Ω mΩ μ _ G hG M γ cstar hM k K hK hind hlaw i s A F hA hsub hF hFi
  let T (y : Fin d → ℤ) (p : Ω × ShellField d) :=
    ∫ x in A y, F y (p.1, x) * partitionShell p.2 k y x i
  let Φ (p : Ω × ShellField d) := ∑ y ∈ s, T y p
  have hT (y : Fin d → ℤ) (hy : y ∈ s) : StronglyMeasurable[G.prod inferInstance] (T y) :=
    @stronglyMeasurable_partition_cell_integral d Ω G k y i (A y) (F y) (hF y hy)
  have hΦ : StronglyMeasurable[G.prod inferInstance] Φ :=
    (s.measurable_fun_sum fun y hy ↦ (hT y hy).measurable).stronglyMeasurable
  let I (y : Fin d → ℤ) (ω : Ω) := ∫ x in A y, |F y (ω, x)|
  have hI (y : Fin d → ℤ) (hy : y ∈ s) : Measurable[G] (I y) := by
    let : MeasurableSpace Ω := G
    simpa only [Real.norm_eq_abs] using
      ((hF y hy).norm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (A y))).measurable
  have hm : Measurable[G] (fun ω ↦ C * (3 : ℝ) ^ ((M.gamma - 1) * (k : ℝ)) *
      √(∑ y ∈ s, I y ω ^ 2)) :=
    (s.measurable_fun_sum fun y hy ↦ (hI y hy).pow_const _).sqrt.const_mul _
  refine (condPsi2Le_comp_iff hG hK hind hΦ).2 ⟨hm, .of_forall fun ω ↦ ⟨by positivity, ?_⟩⟩
  have hΦω : Measurable fun j ↦ Φ (ω, j) :=
    hΦ.measurable.comp (@measurable_prodMk_left Ω (ShellField d) G _ ω)
  have hcopy := @psi2Norm_partition_copy_law Ω (ℤ → ShellField d) (ShellField d) mΩ
    MeasurableSpace.pi _ μ M.P.toMeasure K (fun a ↦ a k) hK (measurable_pi_apply k) hlaw
    (fun j ↦ Φ (ω, j)) hΦω
  change psi2Norm ((fun j ↦ Φ (ω, j)) ∘ K) μ ≤ _
  rw [hcopy]
  have hω (y : Fin d → ℤ) (hy : y ∈ s) : Measurable fun x ↦ F y (ω, x) :=
    (hF y hy).comp (@measurable_prodMk_left Ω (Vec d) G _ ω)
  exact HC M γ cstar hM k i s A (fun y x ↦ F y (ω, x)) hA hsub hω (hFi ω)

end AnomalousScaling.FirstOrder
