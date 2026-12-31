module

public import AnomalousScaling.Weighted.Base.Locality
import AnomalousScaling.Weighted.Base.Completion
import AnomalousScaling.Weighted.Base.ShellGauge
import AnomalousScaling.Weighted.Base.Tail

/-!
# Local errors after upper-shell completion

AZ 08:361–365. On a fixed lower prefix choose a completion which has a
small resampled tail and satisfies the ABK26 good-event estimate.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root Cutoff

variable {d : ℕ}

private theorem base_prefix_mem_iff {l top : ℤ} (hlt : l ≤ top)
    {A : Set (ShellSeq d)} (hA : MeasurableSet[shellIndexSigma (Set.Iic l)] A)
    {ω ξ : ShellSeq d} (hξ : ∀ k ≤ top, ξ k = ω k) :
    ξ ∈ A ↔ ω ∈ A := by
  let lo := fun ω : ShellSeq d ↦ fun k : {k : ℤ // k ≤ l} ↦ ω k.1
  let m := MeasurableSpace.comap lo inferInstance
  have hlo : Measurable[m] lo := Measurable.of_comap_le le_rfl
  have hle : shellIndexSigma (d := d) (Set.Iic l) ≤ m :=
    iSup₂_le fun k hk ↦ ((measurable_pi_apply ⟨k, hk⟩).comp hlo).comap_le
  obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.1 (hle _ hA)
  exact iff_of_eq (congrArg (· ∈ B) (funext fun k ↦ hξ k.1 (k.2.trans hlt)))

private theorem base_tsum_upper_split {l top : ℤ} (hlt : l ≤ top) (f : ℤ → ℝ≥0∞) :
    (∑' k : {k : ℤ // l < k}, f k.1) =
      (∑ k ∈ Finset.Ioc l top, f k) + ∑' k : {k : ℤ // top < k}, f k.1 := by
  let ι := {k : ℤ // l < k}
  let S : Set ι := {k | k.1 ≤ top}
  let T := Finset.Ioc l top
  let eT : T ≃ S :=
    { toFun := fun k ↦ ⟨⟨k.1, (Finset.mem_Ioc.1 k.2).1⟩, (Finset.mem_Ioc.1 k.2).2⟩
      invFun := fun k ↦ ⟨k.1.1, Finset.mem_Ioc.2 ⟨k.1.2, k.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eH : {k : ℤ // top < k} ≃ ↥(Sᶜ) :=
    { toFun := fun k ↦ ⟨⟨k.1, hlt.trans_lt k.2⟩, not_le_of_gt k.2⟩
      invFun := fun k ↦ ⟨k.1.1, lt_of_not_ge k.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlo : (∑' k : S, f k.1.1) = ∑ k ∈ T, f k := by
    calc
      _ = ∑' k : T, f k.1 := (eT.tsum_eq (fun k : S ↦ f k.1.1)).symm
      _ = _ := by rw [tsum_fintype, Finset.sum_coe_sort]
  have hhi : (∑' k : ↥(Sᶜ), f k.1.1) = ∑' k : {k : ℤ // top < k}, f k.1 :=
    (eH.tsum_eq (fun k : ↥(Sᶜ) ↦ f k.1.1)).symm
  have hsplit : (∑' k : S, f k.1.1) + (∑' k : ↥(Sᶜ), f k.1.1) = ∑' k : ι, f k.1 :=
    ENNReal.summable.tsum_add_tsum_compl (s := S) (f := fun k : ι ↦ f k.1) ENNReal.summable
  rw [← hsplit, hlo, hhi]

private theorem base_upperBudget_split (γ : ℝ) (hγ : γ < 1) (w : Window d)
    {top i : ℤ} (hit : i ≤ w.scale) (hlt : w.scale ≤ top)
    (ω : ShellSeq d) {x B : ℝ}
    (hx : windowShellSum γ top w ω = x)
    (hB : (∑' k : {k : ℤ // top < k}, ENNReal.ofReal
      ((3 : ℝ) ^ (-((1 - γ) * ((k.1 : ℝ) - top))) * windowShellSize γ k.1 w (ω k.1))) ≤
      ENNReal.ofReal B) :
    (∑' k : {k : ℤ // w.scale < k}, ENNReal.ofReal
      ((3 : ℝ) ^ (-((1 - γ) * ((k.1 : ℝ) - i))) * windowShellSize γ k.1 w (ω k.1))) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-((1 - γ) * ((w.scale : ℝ) - i))) * x) + ENNReal.ofReal B := by
  rw [base_tsum_upper_split hlt (fun k ↦ ENNReal.ofReal
    ((3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - i))) * windowShellSize γ k w (ω k)))]
  apply add_le_add
  · let r := (3 : ℝ) ^ (-((1 - γ) * ((w.scale : ℝ) - i)))
    let f := fun k : ℤ ↦ (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - w.scale))) * windowShellSize γ k w (ω k)
    have hr : 0 ≤ r := Real.rpow_nonneg three_pos.le _
    have hf (k : ℤ) : 0 ≤ f k := mul_nonneg (Real.rpow_nonneg three_pos.le _) (windowShellSize_nonneg _ _ _ _)
    have he (k : ℤ) : (3 : ℝ) ^ (-((1 - γ) * ((k : ℝ) - i))) * windowShellSize γ k w (ω k) =
        r * f k := by
      dsimp only [r, f]
      rw [← mul_assoc, ← Real.rpow_add three_pos]
      congr 2
      ring
    simp only [he]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg hr (hf k)), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (by rw [← hx]; exact le_rfl)
  · refine (ENNReal.tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (windowShellSize_nonneg _ _ _ _))).trans hB
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left (show (i : ℝ) ≤ top by exact_mod_cast hit.trans hlt)
      (k.1 : ℝ)) (sub_nonneg.2 hγ.le)
    linarith only [h]

private theorem base_depth_budget {γ t x : ℝ} (hγ : γ < 1) (ht : 0 < t) (hx : 0 ≤ x)
    {i l : ℤ} (hi : i ≤ l - (windowDepth γ t x : ℤ)) :
    (3 : ℝ) ^ (-((1 - γ) * ((l : ℝ) - i))) * x ≤ t / 4 := by
  have hi' : (windowDepth γ t x : ℝ) ≤ (l : ℝ) - i := by
    exact_mod_cast (show (windowDepth γ t x : ℤ) ≤ l - i by omega)
  have hc := (le_rpow_windowDepth hγ ht hx).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hi' (sub_nonneg.2 hγ.le)))
  rw [Real.rpow_neg three_pos.le, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos three_pos _)]
  rw [div_le_iff₀ ht] at hc
  linarith only [hc]

private theorem base_shellPull_translate (R : Mat d) (y z : Vec d) (j : ShellField d) :
    ShellField.translate z (shellPull R y j) = shellPull R (y + z) j := by
  refine ShellField.ext fun x ↦ ?_
  rw [ShellField.translate_apply]
  simp only [shellPull_apply, rigidPull, add_assoc, add_comm z y]

/-- The good local events give the homogenization error bound of AZ (08:363)
for every cutoff between the scale of the window and the top. -/
theorem exists_baseLocalError_le (d : ℕ) [NeZero d] :
    ∃ C > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ (M : ABKModel d), IsRotationInvariant M →
      M.gamma ≤ C⁻¹ * Disorder.cstar M ^ (10 : ℕ) → M.gamma ≤ 1 / 256 →
      ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      M.gamma * |Real.log M.gamma| ^ (2 : ℕ) ≤
        (1 / 32 : ℝ) ^ (3 / 2 : ℝ) * Disorder.cstar M ^ (2 : ℕ) * δ →
      let t := baseThreshold (Disorder.cstar M) M.gamma δ
      4 * B ≤ t →
      ∀ (w : Window d) (top : ℤ), w.scale ≤ top →
      ∀ i ≤ w.scale, ∀ z ∈ openCubeSet (originCube d w.scale),
      ∀ᵐ ω ∂M.P.toMeasure,
        let η := windowSample M w ω
        i ≤ w.scale - (windowDepth M.gamma t (windowShellSum M.gamma top w ω) : ℤ) →
        η ∈ baseLocalGood M w.scale δ i z →
        ∀ L ∈ Finset.Icc w.scale top,
          homogErrorS (1 / 32) 1 z i (fun x ↦ coeffField M.nu L η.1 x -
            volumeAverageMat (cube z i) (fun y ↦ cutoffSum L η.1 y - cutoffSum i η.1 y))
            (sigmaBar M i) ≤ C * δ := by
  obtain ⟨C, hC, hcap⟩ := ae_baseLocalGood_cutoff_error_le (d := d)
  obtain ⟨B, hB, htail⟩ := exists_base_upperShellEvent d
  refine ⟨C, hC, B, hB, ?_⟩
  intro M hrot hM hγ δ hδ hlog t ht w top hlt i hi z hz
  have hγ' : M.gamma ≤ 1 / 4 := hγ.trans (by norm_num)
  have hγ₁ : M.gamma < 1 := hγ'.trans_lt (by norm_num)
  have ht₀ : 0 < t := (mul_pos (by norm_num) hB).trans_le ht
  obtain ⟨hE, hEpos⟩ := htail M hγ' w top hlt
  obtain ⟨A, hA, hAae⟩ := exists_baseLocalGood_prefix M hrot w δ hi hz
  have hcap' := (measurePreserving_windowSample M hrot w).quasiMeasurePreserving.ae
    (hcap M hM hγ δ hδ hlog w.scale i hi z)
  have hG := (hAae.and (windowSample_ae M w)).and hcap'
  have hcomplete := ae_exists_shellCompletion M top hG hE hEpos
  filter_upwards [hAae, windowSample_ae M w, hcomplete] with ω hω hωenv hωcomp
  intro η hidepth hloc L hL
  obtain ⟨ξ, ⟨⟨⟨hξA, hξenv⟩, hξcap⟩, hξE⟩, hprefix⟩ := hωcomp
  let η' := windowSample M w ξ
  have hloc' : η' ∈ baseLocalGood M w.scale δ i z :=
    hξA.2 ((base_prefix_mem_iff hlt hA hprefix).2 (hω.1 hloc))
  have hsum : windowShellSum M.gamma top w ξ = windowShellSum M.gamma top w ω := by
    unfold windowShellSum
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hprefix k (Finset.mem_Ioc.1 hk).2]
  have htail' : (∑' k : {k : ℤ // w.scale < k}, ENNReal.ofReal
      ((3 : ℝ) ^ ((2 - M.gamma) * (i : ℝ)) *
        shellW1InfGradNorm i ((translateCutoffSample z η').1 k.1))) ≤
        ENNReal.ofReal (t / 2) := by
    calc
      _ ≤ ∑' k : {k : ℤ // w.scale < k}, ENNReal.ofReal
          ((3 : ℝ) ^ (-((1 - M.gamma) * ((k.1 : ℝ) - i))) * windowShellSize M.gamma k.1 w (ξ k.1)) := by
        refine ENNReal.tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
        change _ * shellW1InfGradNorm i (ShellField.translate z (η'.1 k.1)) ≤ _
        rw [show η'.1 = envPull (w.rot : Mat d) w.centre ξ from hξenv, envPull, base_shellPull_translate]
        exact base_shellW1InfGradNorm_le M.gamma w hi k.2 hz _
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (-((1 - M.gamma) * ((w.scale : ℝ) - i))) *
          windowShellSum M.gamma top w ω) + ENNReal.ofReal B :=
        base_upperBudget_split M.gamma hγ₁ w hi hlt ξ hsum hξE
      _ ≤ ENNReal.ofReal (t / 2) := by
        have hBt : B ≤ t / 4 := by linarith only [ht]
        refine (add_le_add (ENNReal.ofReal_le_ofReal (base_depth_budget hγ₁ ht₀
          (windowShellSum_nonneg _ _ _ _) hidepth)) (ENNReal.ofReal_le_ofReal hBt)).trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
  have hiL : i ≤ L := hi.trans (Finset.mem_Icc.1 hL).1
  rw [← homogErrorS_cutoff_sub_average_congr_prefix M hiL (Finset.mem_Icc.1 hL).2 z
    (show ∀ k ≤ top, η'.1 k = η.1 k from fun k hk ↦ by
      rw [show η'.1 = envPull (w.rot : Mat d) w.centre ξ from hξenv,
        show η.1 = envPull (w.rot : Mat d) w.centre ω from hωenv, envPull, envPull, hprefix k hk])]
  exact hξcap hloc' htail' L hiL

end AnomalousScaling.Weighted
