module

public import AnomalousScaling.Weighted.Defs.Window
public import AnomalousScaling.Frozen.Defs.PointRangeDependence
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Prelim.Shared.ShellSigma

/-!
# Outside and inside σ-algebras of a window of the tree

AZ Lemma `l.wt.sigma` (`sections/08-weighted.tex:125-140`): the inside σ-algebra `ℐ_w` of a
window is independent of its outside σ-algebra `𝒰_w`; at a child `v` of a window `w` of a tree,
if `3^h ≥ ρ_c + 3`, then `𝒰_w ⊆ 𝒰_v`, `Ω_v ⊆ N_1(w) ⊆ Ω_w`, `ℒ_v ⊆ ℐ_w ⊆ ℒ_w` and `ℒ_v` is
independent of `𝒰_w`.

Part (a) uses the finite range of the shells of scale at most `l` (`l.pre.pullback`(a)) and the
independence of the shells of different scales; it holds for every window.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- If `A, B ≤ S` are independent and `U` is independent of `S`, then `A` is independent of
`B ∨ U`. -/
theorem wtIndep_sup {Ω : Type*} {A B U S : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hS : S ≤ mΩ) (hU : U ≤ mΩ) (hAS : A ≤ S)
    (hBS : B ≤ S) (hSU : Indep S U μ) (hAB : Indep A B μ) : Indep A (B ⊔ U) μ := by
  rw [Indep_iff] at hSU hAB
  refine IndepSets.indep (hAS.trans hS) (sup_le (hBS.trans hS) hU)
    (p1 := {s | MeasurableSet[A] s})
    (p2 := Set.image2 (· ∩ ·) {t | MeasurableSet[B] t} {u | MeasurableSet[U] u})
    (@MeasurableSpace.isPiSystem_measurableSet _ A) ?_
    (@MeasurableSpace.generateFrom_measurableSet _ A).symm ?_ ?_
  · rintro _ ⟨t, ht, u, hu, rfl⟩ _ ⟨t', ht', u', hu', rfl⟩ _
    exact ⟨t ∩ t', MeasurableSet.inter (m := B) ht ht', u ∩ u',
      MeasurableSet.inter (m := U) hu hu', Set.inter_inter_inter_comm _ _ _ _⟩
  · refine le_antisymm (sup_le (fun t ht ↦ ?_) fun u hu ↦ ?_)
      (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨t, ht, Set.univ, MeasurableSet.univ (m := U), Set.inter_univ t⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, MeasurableSet.univ (m := B), u, hu, Set.univ_inter u⟩
    · rintro _ ⟨t, ht, u, hu, rfl⟩
      exact MeasurableSet.inter (m := B ⊔ U) ((le_sup_left : B ≤ B ⊔ U) t ht)
        ((le_sup_right : U ≤ B ⊔ U) u hu)
  · rw [IndepSets_iff]
    rintro s _ hs ⟨t, ht, u, hu, rfl⟩
    rw [← Set.inter_assoc, hSU _ u (MeasurableSet.inter (m := S) (hAS s hs) (hBS t ht)) hu,
      hSU t u (hBS t ht) hu, hAB s t hs ht, mul_assoc]

theorem wtIsOpen_nbhd (w : Window d) (a : ℝ) : IsOpen (w.nbhd a) := by
  have h : w.nbhd a = ⋃ y ∈ w.carrier,
      {x | vecNorm (x - y) < a * Real.sqrt d * (3 : ℝ) ^ w.scale} := by
    ext x
    simp [Window.nbhd]
  rw [h]
  refine isOpen_biUnion fun y _ ↦ isOpen_lt ?_ continuous_const
  unfold vecNorm
  fun_prop

/-- **Lemma `l.wt.sigma`(a)**: `ℐ_w` and `𝒰_w` are independent. -/
theorem indep_insideSigma_outsideSigma (M : ABKModel d) (hrange : PointRangeDependence M)
    (w : Window d) : Indep (insideSigma M w) (outsideSigma M w) M.P.toMeasure := by
  set far : Set (Vec d) := (closure (w.nbhd (rho2 d)))ᶜ with hfar
  -- `N_1(w)` and the far region are at distance `(ρ₂ - 1) √d 3^l ≥ √d 3^l`
  have hdist : ∀ x ∈ w.nbhd 1, ∀ x' ∈ far,
      Real.sqrt d * (3 : ℝ) ^ w.scale ≤ vecNorm (x - x') := by
    rintro x ⟨y, hy, hxy⟩ x' hx'
    have h1 : rho2 d * Real.sqrt d * (3 : ℝ) ^ w.scale ≤ vecNorm (x' - y) :=
      not_lt.1 fun h ↦ hx' (subset_closure ⟨y, hy, h⟩)
    have h2 : vecNorm (x' - y) ≤ vecNorm (x - x') + vecNorm (x - y) := by
      unfold vecNorm
      simp only [WithLp.toLp_sub]
      rw [norm_sub_rev (WithLp.toLp 2 x) (WithLp.toLp 2 x')]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h3 : (2 : ℝ) ≤ rho2 d := by
      have : (1 : ℝ) ≤ (3 : ℝ) ^ cG d := one_le_pow₀ (by norm_num)
      unfold rho2
      linarith only [this]
    have h4 := mul_le_mul_of_nonneg_right h3
      (mul_nonneg (Real.sqrt_nonneg d) (zpow_nonneg (zero_le_three (α := ℝ)) w.scale))
    linarith only [h1, h2, h4, hxy]
  -- the generators of `𝓕_{≤l}(N_1(w))`, of `𝓕_{≤l}(far)` and of the shells above `l`
  set G : Set (Vec d) → MeasurableSpace (ℤ → ShellField d) := fun V ↦
    ⨆ k ≤ w.scale, ⨆ x ∈ V,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance with hG
  have hG_le : ∀ V, G V ≤ shellsSigma d (Set.Iic w.scale) := fun V ↦
    iSup₂_le fun k hk ↦ iSup₂_le fun x _ ↦ le_iSup₂_of_le k hk <| by
      rw [show (fun ω : ℤ → ShellField d ↦ ω k x) = (fun j : ShellField d ↦ j x) ∘ (· k) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (ShellField.measurable_eval x).comap_le
  have hshells := indep_shellsSigma M (Set.Iic_disjoint_Ioi (le_refl w.scale))
  have hnear : Indep (G (w.nbhd 1)) (G far) M.P.toMeasure :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (indep_sigmaLE M hrange w.scale (U := w.nbhd 1) (U' := far)
        (wtIsOpen_nbhd w 1).measurableSet isClosed_closure.measurableSet.compl hdist)
      le_sup_left) le_sup_left
  have h := indep_completion
    (wtIndep_sup (shellsSigma_le_pi _) (shellsSigma_le_pi _) (hG_le _) (hG_le _) hshells hnear)
  refine indep_of_indep_of_le_right h (sup_le (sup_le ?_ le_sup_right) ?_)
  · exact le_trans (show shellsSigma d (Set.Ioi w.scale) ≤
      G far ⊔ shellsSigma d (Set.Ioi w.scale) from le_sup_right) le_sup_left
  · exact sup_le_sup_right (show G far ≤ G far ⊔ shellsSigma d (Set.Ioi w.scale) from le_sup_left) _

/-- AZ Lemma 8.5 (`l.wt.sigma`, `sections/08-weighted.tex:125-140`): monotonicity of the
restricted-shell σ-algebra `sigmaLE M l U` (the completion of the σ-algebra generated by the shell
fields of scale at most `l` at points of `U`) in both the cutoff and the observation set: if
`l ≤ l'` and `U ⊆ U'` then `sigmaLE M l U ≤ sigmaLE M l' U'`. It gives the inclusions
`ℒ_v ⊆ ℐ_w ⊆ ℒ_w` of the inside σ-algebras of a window and its child. -/
theorem wtSigmaLE_mono (M : ABKModel d) {l l' : ℤ} (hl : l ≤ l') {U U' : Set (Vec d)}
    (hU : U ⊆ U') : sigmaLE M l U ≤ sigmaLE M l' U' := by
  unfold sigmaLE completion
  refine sup_le_sup_right (iSup₂_le fun k hk ↦ iSup₂_le fun x hx ↦ ?_) _
  exact le_iSup_of_le k (le_iSup_of_le (hk.trans hl) (le_iSup_of_le x
    (le_iSup_of_le (hU hx) le_rfl)))

private theorem wtNbhd_child_subset {h : ℕ} {w : Window d} {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 h) {a b : ℝ} (hab : a ≤ b * 3 ^ h) :
    (childWindow h w z).nbhd a ⊆ w.nbhd b := by
  rintro x ⟨y, hy, hxy⟩
  refine ⟨y, carrier_childWindow_subset hz hy, hxy.trans_le ?_⟩
  have e : (3 : ℝ) ^ w.scale = 3 ^ h * (3 : ℝ) ^ (childWindow h w z).scale := by
    rw [← zpow_natCast (3 : ℝ) h, ← zpow_add₀ three_ne_zero]
    exact congrArg _ (add_sub_cancel (h : ℤ) w.scale).symm
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg d))
    (zpow_nonneg zero_le_three _)).trans_eq ?_
  rw [e]
  ring

private theorem wtOutsideSigma_le_child (M : ABKModel d) {h : ℕ} {w : Window d} {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d 0 h) : outsideSigma M w ≤ outsideSigma M (childWindow h w z) := by
  have hl : (childWindow h w z).scale ≤ w.scale := sub_le_self _ (Int.natCast_nonneg h)
  have hGT : sigmaGT M w.scale ≤ sigmaGT M (childWindow h w z).scale := by
    unfold sigmaGT completion
    refine sup_le_sup_right (iSup₂_le fun k hk ↦ ?_) _
    exact le_iSup_of_le k (le_iSup_of_le (hl.trans_lt hk) le_rfl)
  have hfar : (closure (w.nbhd (rho2 d)))ᶜ ⊆
      (closure ((childWindow h w z).nbhd (rho2 d)))ᶜ := by
    have h0 : 0 ≤ rho2 d := by unfold rho2; positivity
    exact Set.compl_subset_compl.2 (closure_mono (wtNbhd_child_subset hz
      (le_mul_of_one_le_right h0 (one_le_pow₀ (by norm_num)))))
  have hnull : MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0} ≤
      sigmaGT M (childWindow h w z).scale :=
    le_sup_right (α := MeasurableSpace (ℤ → ShellField d))
  refine sup_le (hGT.trans le_sup_left) ?_
  unfold sigmaLE completion
  refine sup_le (iSup₂_le fun k _ ↦ iSup₂_le fun x hx ↦ ?_) (hnull.trans le_sup_left)
  rcases le_or_gt k (childWindow h w z).scale with hk | hk
  · refine le_trans ?_ (le_sup_right (a := sigmaGT M (childWindow h w z).scale))
    refine le_trans ?_ le_sup_left
    exact le_iSup_of_le k (le_iSup_of_le hk (le_iSup_of_le x (le_iSup_of_le (hfar hx) le_rfl)))
  · refine le_trans ?_ le_sup_left
    unfold sigmaGT completion
    refine le_trans ?_ le_sup_left
    refine le_iSup_of_le k (le_iSup_of_le hk ?_)
    rw [show (fun ω : ℤ → ShellField d ↦ ω k x) = (fun j : ShellField d ↦ j x) ∘ (· k) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (ShellField.measurable_eval x).comap_le

/-- **Lemma `l.wt.sigma`(b)**: let `w` be a window of the tree of `V`, with the root cutoff
`c_V ≥ l_V`, let `v = childWindow h w z` be a child of `w` and `3^h ≥ ρ_c + 3`. Then
`𝒰_w ⊆ 𝒰_v`, `Ω_v ⊆ N_1(w) ⊆ Ω_w`, `ℒ_v ⊆ ℐ_w ⊆ ℒ_w`, and `ℒ_v` is independent of `𝒰_w`.
The first clause records the cutoff `c_v = l_w` of the child. -/
theorem treeWindow_child_sigma (M : ABKModel d) (hrange : PointRangeDependence M) {n : ℤ}
    {h r : ℕ} {V w : Window d} {cV : ℤ} (hcV : V.scale ≤ cV) (hw : IsTreeWindow n h r V w)
    (hh : rhoC d + 3 ≤ 3 ^ h) {z : Fin d → ℤ} (hz : z ∈ cellIndex d 0 h) :
    treeCutoff h V cV (childWindow h w z) = w.scale ∧
      outsideSigma M w ≤ outsideSigma M (childWindow h w z) ∧
      (childWindow h w z).nbhd (rhoC d + 3) ⊆ w.nbhd 1 ∧
      w.nbhd 1 ⊆ w.nbhd (rhoC d + 3) ∧
      localSigma M (childWindow h w z) (treeCutoff h V cV (childWindow h w z)) ≤
        insideSigma M w ∧
      insideSigma M w ≤ localSigma M w (treeCutoff h V cV w) ∧
      Indep (localSigma M (childWindow h w z) (treeCutoff h V cV (childWindow h w z)))
        (outsideSigma M w) M.P.toMeasure := by
  have hρ : 1 ≤ rhoC d + 3 := by
    have : (0 : ℝ) ≤ (3 : ℝ) ^ cG d := by positivity
    unfold rhoC rho2
    linarith only [this]
  have h0 : h ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) ≤ (3 : ℝ) ^ cG d := by positivity
    unfold rhoC rho2 at hh
    rw [pow_zero] at hh
    linarith only [this, hh]
  have hwV : w.scale ≤ V.scale := by
    clear hz
    induction hw with
    | root => exact le_rfl
    | child _ _ _ _ ih => exact (sub_le_self _ (Int.natCast_nonneg h)).trans ih
  -- `c_v = l_w` and `c_w ≥ l_w`
  have hcv : treeCutoff h V cV (childWindow h w z) = w.scale := by
    have hne : childWindow h w z ≠ V := fun e ↦ by
      have e' : w.scale - h = V.scale := congrArg Window.scale e
      lia
    rw [treeCutoff, ite_eq_right hne]
    exact sub_add_cancel w.scale (h : ℤ)
  have hcw : w.scale ≤ treeCutoff h V cV w := by
    unfold treeCutoff
    split_ifs with e
    · exact e ▸ hcV
    · exact le_add_of_nonneg_right (Int.natCast_nonneg h)
  have hΩ : (childWindow h w z).nbhd (rhoC d + 3) ⊆ w.nbhd 1 :=
    wtNbhd_child_subset hz (by rwa [one_mul])
  have hLI : localSigma M (childWindow h w z) (treeCutoff h V cV (childWindow h w z)) ≤
      insideSigma M w := wtSigmaLE_mono M hcv.le hΩ
  exact ⟨hcv, wtOutsideSigma_le_child M hz, hΩ, w.nbhd_mono hρ, hLI,
    wtSigmaLE_mono M hcw (w.nbhd_mono hρ),
    indep_of_indep_of_le_left (indep_insideSigma_outsideSigma M hrange w) hLI⟩

end AnomalousScaling.Weighted
