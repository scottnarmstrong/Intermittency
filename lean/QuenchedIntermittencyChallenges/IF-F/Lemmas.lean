module
public import QuenchedIntermittencyChallenges.AS.Vocabulary
import QuenchedIntermittencyChallenges.Bridge.AS

/-! Rescaling the shells while preserving the zero-shell law. -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise Pointwise

namespace IntermittencyChallenge
noncomputable section
variable {d : ℕ}

attribute [-instance] Homogenization.instMeasurableSpaceVec
  Homogenization.instMeasurableSpaceMat Homogenization.instMatMeasurableSpace
  Homogenization.instMeasurableSpaceCoeffField

private theorem rescaleShell_ext {i j : Shell d} (h : ∀ x, i x = j x) : i = j := by
  cases i; cases j; congr; exact funext h

private def rescaleShell (c : ℝ) (j : Shell d) : Shell d :=
  ⟨fun x ↦ c • j x, j.contDiff.const_smul c, fun x ↦ by simp [j.skew x]⟩

private theorem meas_shell {α} [MeasurableSpace α] {f : α → Shell d}
    (h : ∀ x, Measurable fun a ↦ f a x) : Measurable f := by
  apply measurable_comap_iff.2
  exact measurable_pi_iff.2 h

private theorem meas_eval (x : Vec d) : Measurable fun j : Shell d ↦ j x :=
  (measurable_pi_apply x).comp (comap_measurable Shell.toFun)

private theorem measurable_shellToFun : Measurable (Shell.toFun (d := d)) := comap_measurable _

private theorem meas_sc (c : ℝ) : Measurable (rescaleShell (d := d) c) :=
  meas_shell fun x ↦ (meas_eval x).const_smul c

/-- multiply the `k`-th shell by `3^{δk}` -/
private def rescaleEnv (δ : ℝ) : Env d ≃ᵐ Env d where
  toFun ω k := rescaleShell ((3 : ℝ) ^ (δ * k)) (ω k)
  invFun ω k := rescaleShell ((3 : ℝ) ^ (-(δ * k))) (ω k)
  left_inv ω := by
    funext k; apply rescaleShell_ext; intro x
    simp [rescaleShell, smul_smul, ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  right_inv ω := by
    funext k; apply rescaleShell_ext; intro x
    simp [rescaleShell, smul_smul, ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
  measurable_toFun := measurable_pi_iff.2 fun k ↦ (meas_sc _).comp (measurable_pi_apply k)
  measurable_invFun := measurable_pi_iff.2 fun k ↦ (meas_sc _).comp (measurable_pi_apply k)

private theorem rescaleEnv_zero (δ : ℝ) (ω : Env d) : rescaleEnv δ ω 0 = ω 0 := by
  apply rescaleShell_ext; intro x; change (3 : ℝ) ^ (δ * ((0:ℤ):ℝ)) • ω 0 x = _; simp

private theorem rescaleEnv_apply (δ : ℝ) (ω : Env d) (k : ℤ) (x : Vec d) :
    rescaleEnv δ ω k x = (3 : ℝ) ^ (δ * k) • ω k x := rfl

private theorem map_rescaleEnv {E} [MeasurableSpace E] (P : Measure (Env d)) (δ : ℝ) {F : Env d → E}
    (hF : Measurable F) : (P.map (rescaleEnv δ)).map F = P.map (fun ω ↦ F (rescaleEnv δ ω)) :=
  Measure.map_map hF (rescaleEnv δ).measurable

private theorem meas_smul {α} [MeasurableSpace α] (c : ℝ) {f : α → Mat d} (hf : Measurable f) :
    Measurable fun a ↦ c • f a := by
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  have h := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)
  exact h.const_mul c

private theorem meas_conj (A B : Mat d) : Measurable fun M : Mat d ↦ A * M * B := by
  refine measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_
  simp only [Matrix.mul_apply, Finset.sum_mul]
  fun_prop

private theorem isShellModel_map_rescaleEnv {P : Measure (Env d)} {γ γ' cstar : ℝ} (hP : IsShellModel P γ cstar) :
    IsShellModel (P.map (rescaleEnv (γ' - γ))) γ' cstar := by
  set δ := γ' - γ with hδ
  have := hP.isProbabilityMeasure
  have h0 : ∀ ω : Env d, rescaleEnv δ ω 0 = ω 0 := rescaleEnv_zero δ
  have hk (k : ℤ) : Measurable fun ω : Env d ↦ ω k := measurable_pi_apply k
  have hkf (k : ℤ) : Measurable fun ω : Env d ↦ (ω k).1 := measurable_shellToFun.comp (hk k)
  refine ⟨⟨by rw [(rescaleEnv δ).map_apply, Set.preimage_univ, measure_univ]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hP.indep.comp (fun k ↦ rescaleShell ((3 : ℝ) ^ (δ * k))) (fun k ↦ meas_sc _)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
    intro S s hs
    simp only [(rescaleEnv δ).map_apply, Set.preimage_iInter]
    exact h S hs
  · intro k
    have hm2 : Measurable fun (ω : Env d) x ↦ (3 : ℝ) ^ (γ' * k) • ω 0 ((3 : ℝ) ^ (-k) • x) :=
      measurable_pi_iff.2 fun x ↦ (meas_sc _ |>.comp (hk 0) |> (meas_eval ((3 : ℝ) ^ (-k) • x)).comp)
    rw [map_rescaleEnv P δ (hkf k), map_rescaleEnv P δ hm2]
    simp only [h0]
    have hs : Measurable fun f : Vec d → Mat d ↦ fun x ↦ (3 : ℝ) ^ (δ * k) • f x :=
      measurable_pi_iff.2 fun x ↦ meas_smul _ (measurable_pi_apply x)
    have hm1 : Measurable fun (ω : Env d) x ↦ (3 : ℝ) ^ (γ * k) • ω 0 ((3 : ℝ) ^ (-k) • x) :=
      measurable_pi_iff.2 fun x ↦ (meas_eval ((3 : ℝ) ^ (-k) • x)).comp ((meas_sc _).comp (hk 0))
    have h := congrArg (Measure.map fun f : Vec d → Mat d ↦ fun x ↦ (3 : ℝ) ^ (δ * k) • f x)
      (hP.scaling k)
    rw [Measure.map_map hs (hkf k), Measure.map_map hs hm1] at h
    refine h.trans ?_
    congr 1
    funext ω x
    simp only [Function.comp, smul_smul, ← Real.rpow_add (by norm_num : (0:ℝ) < 3)]
    congr 2
    rw [hδ]; ring
  · intro x i k
    have h := hP.mean_zero x i k
    rw [integrable_map_equiv, integral_map_equiv]
    simpa only [h0, Function.comp_def] using h
  · intro y
    have hm : Measurable fun (ω : Env d) x ↦ ω 0 (x + y) :=
      measurable_pi_iff.2 fun x ↦ (meas_eval _).comp (hk 0)
    rw [map_rescaleEnv P δ hm, map_rescaleEnv P δ (hkf 0)]
    simpa only [h0] using hP.stationary y
  · intro U U' hU hU' hsep
    have h := hP.range_dependence U U' hU hU' hsep
    have key (V : Set (Vec d)) (t : Set (Env d))
        (ht : MeasurableSet[⨆ x ∈ V, MeasurableSpace.comap (fun ω : Env d ↦ ω 0 x) inferInstance] t) :
        MeasurableSet[⨆ x ∈ V, MeasurableSpace.comap (fun ω : Env d ↦ ω 0 x) inferInstance]
          (rescaleEnv δ ⁻¹' t) := by
      have e : MeasurableSpace.comap (rescaleEnv (d := d) δ)
          (⨆ x ∈ V, MeasurableSpace.comap (fun ω : Env d ↦ ω 0 x) inferInstance) =
          ⨆ x ∈ V, MeasurableSpace.comap (fun ω : Env d ↦ ω 0 x) inferInstance := by
        simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def, h0]
      rw [← e]
      exact ⟨t, ht, rfl⟩
    rw [Indep_iff] at h ⊢
    intro t₁ t₂ h₁ h₂
    simp only [(rescaleEnv δ).map_apply, Set.preimage_inter]
    exact h _ _ (key U t₁ h₁) (key U' t₂ h₂)
  · intro t ht
    rw [(rescaleEnv δ).map_apply]
    simpa only [Set.preimage_ofPred_eq, h0] using hP.tail t ht
  · intro S hS
    have hm : Measurable fun (ω : Env d) (k : ℤ) x ↦ Sᵀ * ω k (S *ᵥ x) * S :=
      measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun x ↦
        (meas_conj _ _).comp ((meas_eval _).comp (hk k))
    have hi : Measurable fun (ω : Env d) (k : ℤ) ↦ (ω k).1 := measurable_pi_iff.2 hkf
    rw [map_rescaleEnv P δ hm, map_rescaleEnv P δ hi]
    let R : (ℤ → Vec d → Mat d) → ℤ → Vec d → Mat d := fun f k x ↦ (3 : ℝ) ^ (δ * k) • f k x
    have hR : Measurable R := measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun x ↦
      meas_smul (α := ℤ → Vec d → Mat d) (f := fun f ↦ f k x) _
        ((measurable_pi_apply x).comp (measurable_pi_apply k))
    have h := congrArg (Measure.map R) (hP.symm S hS)
    rw [Measure.map_map hR hm, Measure.map_map hR hi] at h
    refine Eq.trans ?_ h
    congr 1
    funext ω k x
    simp [R, rescaleEnv_apply]
  · have hm : Measurable fun (ω : Env d) (k : ℤ) x ↦ -ω k x :=
      measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun x ↦
        ((meas_eval _).comp (hk k)).neg
    have hi : Measurable fun (ω : Env d) (k : ℤ) ↦ (ω k).1 := measurable_pi_iff.2 hkf
    rw [map_rescaleEnv P δ hm, map_rescaleEnv P δ hi]
    let R : (ℤ → Vec d → Mat d) → ℤ → Vec d → Mat d := fun f k x ↦ (3 : ℝ) ^ (δ * k) • f k x
    have hR : Measurable R := measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun x ↦
      meas_smul (α := ℤ → Vec d → Mat d) (f := fun f ↦ f k x) _
        ((measurable_pi_apply x).comp (measurable_pi_apply k))
    have h := congrArg (Measure.map R) hP.neg
    rw [Measure.map_map hR hm, Measure.map_map hR hi] at h
    refine Eq.trans ?_ h
    congr 1
    funext ω k x
    simp [R, rescaleEnv_apply]
  · intro ξ hξ
    obtain ⟨g, hg, hgi⟩ := hP.normalization ξ hξ
    refine ⟨g, ?_, ?_⟩
    · rw [map_rescaleEnv P δ (hk 0)]; simpa only [h0] using hg
    · rw [integral_map_equiv]; simpa only [h0] using hgi

/-- At sufficiently small positive `cstar`, the same zero-shell law is realized by isotropic
models at every `γ ∈ (0, 1/4]`. -/
theorem exists_fixed_law_aux (d : ℕ) (hd : 2 ≤ d) :
    ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ 3 / 2 ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ c0 →
      ∃ μ₀ : Measure (Shell d), ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∃ P : Measure (Env d),
        IsShellModel P γ cstar ∧ IsRotationInvariant P ∧ P.map (fun ω ↦ ω 0) = μ₀ := by
  obtain ⟨c0, h0, h1, H⟩ := Bridge.exists_isShellModel d hd
  refine ⟨c0, h0, h1, fun cstar hc hc' ↦ ?_⟩
  obtain ⟨P, hP, hR⟩ := H cstar hc hc' (1 / 4) (by norm_num) le_rfl
  refine ⟨P.map fun ω ↦ ω 0, fun γ _ _ ↦ ⟨P.map (rescaleEnv (γ - 1 / 4)), isShellModel_map_rescaleEnv hP, ?_, ?_⟩⟩
  · intro R hRo
    have hzero : Measurable (fun ω : Env d ↦ ω 0) := measurable_pi_apply (0 : ℤ)
    have hm : Measurable fun (ω : Env d) x ↦ R * ω 0 (Rᵀ *ᵥ x) * Rᵀ :=
      measurable_pi_iff.2 fun x ↦ (meas_conj _ _).comp ((meas_eval _).comp hzero)
    rw [map_rescaleEnv P _ hm, map_rescaleEnv (F := fun ω : Env d ↦ (ω 0).1) P _ (measurable_shellToFun.comp hzero)]
    simpa only [rescaleEnv_zero] using hR R hRo
  · rw [map_rescaleEnv P _ (measurable_pi_apply 0)]; simp only [rescaleEnv_zero]


end
end IntermittencyChallenge
end
