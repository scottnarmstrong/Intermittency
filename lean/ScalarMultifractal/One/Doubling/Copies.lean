module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import ScalarMultifractal.One.Doubling.Replaced
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Joining.WindowB.Agree
import QuenchedIntermittency.Lower.Bad.PathCopies
import ScalarMultifractal.ExceptionalLeaves.Tests
import ScalarMultifractal.One.Doubling.Chernoff

/-! # Finite-cutoff copies along the ancestors of a cell (Section 14.1, Steps 6a and 6b)

Source: `sections/14b-one.tex:158-184`. At the ancestors of a base cell at scales with step `Δ` the
sample is replaced by independent copies (*Quenched intermittency*, Section 7.2). If a property of a sample
has probability at least `1/4` then, except with probability `e^{-T/200}`, at least one sixth of the `T`
copies have the property and are close to the original sample in energy. The joint law of the sample and the
copies does not depend on the viscosity. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open QuenchedIntermittency QuenchedIntermittency.Moments
open ScalarMultifractal.ExceptionalLeaves
open scoped ENNReal

namespace ScalarMultifractal.One.Doubling

/-- The agreement of the coefficient fields does not depend on the viscosity. -/
private theorem ae_eqOn_coeffField {d T : ℕ} (M : ABKModel d)
    {μ : Measure ((ℤ → ShellField d) × (Fin T → ℤ → ShellField d))}
    (hfst : μ.map Prod.fst = M.P.toMeasure) (hsnd : ∀ t, μ.map (fun q ↦ q.2 t) = M.P.toMeasure)
    {m : Fin T → ℤ} {S : Fin T → Set (Vec d)}
    (h : ∀ᵐ q ∂μ, ∀ t, ∀ k ≤ m t, Set.EqOn (coeffField M.nu k q.1) (coeffField M.nu k (q.2 t)) (S t)) :
    ∀ᵐ q ∂μ, ∀ (v : ℝ) (t : Fin T), ∀ k ≤ m t,
      Set.EqOn (coeffField v k q.1) (coeffField v k (q.2 t)) (S t) := by
  have h₁ : ∀ᵐ q ∂μ, Cutoff.LowerTailGood q.1 := ae_of_ae_map measurable_fst.aemeasurable (hfst ▸ Cutoff.ae_lowerTailGood M)
  have h₂ : ∀ᵐ q ∂μ, ∀ t, Cutoff.LowerTailGood (q.2 t) := ae_all_iff.2 fun t ↦ ae_of_ae_map (μ := μ)
    ((measurable_pi_apply t).comp measurable_snd).aemeasurable (hsnd t ▸ Cutoff.ae_lowerTailGood M)
  filter_upwards [h, h₁, h₂] with q hq g₁ g₂ v t k hk x hx
  have := hq t k hk hx
  simp only [coeffField, g₁, g₂ t, ↓reduceDIte, Cutoff.coefficientCutoff_apply] at this ⊢
  rw [add_left_cancel this]

/-- The choice of the step `Δ`. -/
private theorem exists_depth (C₁ C₂ : ℝ) {p B : ℝ} (hp : 0 < p) (hB : 0 < B) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C₁ * Real.exp (-(2 * ((n + 1 : ℕ) : ℝ))) ≤ p ∧
      C₂ * (3 : ℝ) ^ (-(7 / 4 : ℝ) * (n : ℝ)) ≤ B := by
  have h1 : Tendsto (fun n : ℕ ↦ C₁ * Real.exp (-(2 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 (C₁ * 0)) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul C₁
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul_atTop two_pos
  have h2 : Tendsto (fun n : ℕ ↦ C₂ * (3 : ℝ) ^ (-(7 / 4 : ℝ) * (n : ℝ))) atTop (𝓝 (C₂ * 0)) := by
    refine ((tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp ?_).const_mul C₂
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by norm_num)
  rw [mul_zero] at h1 h2
  exact eventually_atTop.1 ((h1.eventually_le_const hp).and (h2.eventually_le_const hB))

/-- **One window.** Outside an event of probability at most `1/50`, a sample which agrees with `ω` on the
window `x + □_{l+2}` of the ancestor of scale `l` of a point `p`, outside a cube around the ancestor of scale
`a = l - Δ`, replaces `ω` on the window. -/
private theorem exists_replacement_event (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar B : ℝ} (hcstar : 0 < cstar)
    (hB : 0 < B) : ∃ (Δ₀ jd : ℕ) (γ₀ : ℝ), 0 < γ₀ ∧ jd + 20 ≤ Δ₀ ∧ 1 + Real.sqrt d ≤ (3 : ℝ) ^ (jd : ℤ) / 2 ∧
      ∀ γ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ → ∀ Δ : ℕ, Δ₀ ≤ Δ →
      ∀ (a l : ℤ), l = a + Δ → ∀ p : Vec d, ∃ E : Set (ℤ → ShellField d),
        M.P.toMeasure E ≤ ENNReal.ofReal (1 / 50) ∧ ∀ᵐ η ∂M.P.toMeasure, ∀ ω : ℤ → ShellField d,
          (∀ k ≤ l + 2, Set.EqOn (coeffField M.nu k ω) (coeffField M.nu k η)
            (closure (cube (latticePt l (cellOf l p)) (l + 2)) \
              cube (latticePt (a + 2) (cellOf (a + 2) (latticePt a (cellOf a p)))) (a + 2 + jd))) →
          η ∉ E → IsReplaced M B (latticePt l (cellOf l p)) (l + 2) ω η := by
  obtain ⟨Creg, γa, C, hCreg, hγa, hC, HE⟩ := exists_replacement_energy d hd hcstar
  obtain ⟨C₃, γb, hC₃, hγb, HZ⟩ := exists_annulus_errors d hd hcstar (show (0 : ℝ) < 1 / 300 by norm_num)
  obtain ⟨jd, hjd⟩ := pow_unbounded_of_one_lt (2 * (1 + Real.sqrt d)) (by norm_num : (1 : ℝ) < 3)
  have hj (m : ℕ) (hm : jd ≤ m) : 1 + Real.sqrt d ≤ (3 : ℝ) ^ (m : ℤ) / 2 := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hm
    rw [zpow_natCast]
    linarith only [hjd, h]
  obtain ⟨n₀, hn₀⟩ := exists_depth (Creg * Real.exp (2 * Creg)) (C * C₃ ^ 6)
    (show (0 : ℝ) < 1 / 100 by norm_num) hB
  refine ⟨n₀ + jd + 24, jd, min γa γb, lt_min hγa hγb, by omega, hj jd le_rfl, ?_⟩
  intro γ M hM hR hγ Δ hΔ a l hla p
  set x : Vec d := latticePt l (cellOf l p)
  set y : Vec d := latticePt (a + 2) (cellOf (a + 2) (latticePt a (cellOf a p)))
  set i : ℤ := a + 2 + jd with hidef
  have hi : l + 2 - i - 4 = ((Δ - (jd + 4) : ℕ) : ℤ) := by omega
  obtain ⟨X, -, hXt, hXe⟩ := HE γ (hγ.trans (min_le_left _ _)) M hM x (l + 2)
  obtain ⟨hZw, hZa⟩ := HZ γ M hM hR (hγ.trans (min_le_right _ _)) (l + 2)
  let Zann (j : ℤ) := qiresampleZ M (j - 2) (l + 2) (fun k : Fin (exjN d + 1) ↦ exreplCentre y j (exjIdx k))
  have hil : i + 2 ≤ l + 2 + 2 := by omega
  obtain ⟨hdepth, harith⟩ := hn₀ (Δ - (jd + 4)) (by omega)
  refine ⟨{ω | Δ - (jd + 4) + 1 ≤ X ω} ∪
    ({ω | C₃ < qiresampleZ M (l + 2) (l + 2) (N := 0) (fun _ ↦ x) ω} ∪
      ({ω | C₃ < Zann i ω} ∪ {ω | C₃ < Zann (i + 2) ω})), ?_, ?_⟩
  · have h1 := (hXt _).trans (ENNReal.ofReal_le_ofReal hdepth)
    have h2 := (measure_union_le _ _).trans (add_le_add (hZa y i (by omega)) (hZa y (i + 2) hil))
    have h3 := (measure_union_le _ _).trans (add_le_add (hZw x) h2)
    refine ((measure_union_le _ _).trans (add_le_add h1 h3)).trans_eq ?_
    rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> norm_num
  filter_upwards [hXe] with η hη ω hω hE
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hE
  obtain ⟨hX, hw, hz, hz'⟩ := hE
  have hy := (qilowB_replacement_geometry p a l jd (hj jd le_rfl) (by omega)).2.1
  have hsub : cube y (i + 4) ⊆ cube x (l + 2) := by
    have h := (qilowB_replacement_geometry p a l (jd + 2) (hj _ (by omega)) (by push_cast; omega)).2.2.1
    rw [show a + 2 + ((jd + 2 : ℕ) : ℤ) + 2 = i + 4 by push_cast; ring] at h
    exact subset_closure.trans h
  have hann (j : ℤ) (hij : i ≤ j) (hj : j ≤ i + 2) : Zann j ω = Zann j η :=
    qiresampleZ_annulus_eq M (hj.trans hil) hω
      ((TwoLevel.chainA_cube_subset _ (by omega)).trans (hsub.trans subset_closure))
      (TwoLevel.chainA_cube_subset _ hij)
  refine ⟨cube y (i + 2), (cube_isDomain y (i + 2)).1.measurableSet,
    (TwoLevel.chainA_cube_subset _ (by omega)).trans hsub, fun ξ hξ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hη ω y i C₃ (by rwa [show l + 2 - 1 = l + 1 by ring]) hsub
    (by rw [hi]; exact_mod_cast Nat.lt_succ_iff.1 hX)
    ((hω _ le_rfl).mono (Set.sdiff_subset_sdiff_left subset_closure)) hw
    ((hann _ le_rfl (by omega)).trans_le hz) ((hann _ (by omega) le_rfl).trans_le hz') ξ hξ
  refine ⟨h1, h2, h3, h4.trans ?_⟩
  have hvol : (volume (cube x (l + 2))).toReal = (3 : ℝ) ^ ((d : ℝ) * ((l + 2 : ℤ) : ℝ)) := by
    rw [TwoLevel.chain_volume_cube, mul_comm (d : ℝ), Real.rpow_mul (by norm_num), Real.rpow_intCast,
      Real.rpow_natCast]
  rw [hi, Int.cast_natCast, hvol]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right harith (by positivity))
    (Annealed.sigmaBar M _).2.le

open Classical in
/-- **Good copies.** For the ancestors `x_t + □_{l_t}` of a base cell of scale `L`, `l_t = L + (t+1)Δ`,
`t < T`, there is a joint law of the sample `ω` and copies `η_t` such that, for every viscosity and all
events `𝒜_t` of probability at least `1/4`, at least `T/6` of the copies are in `𝒜_t` and replace `ω` on
the window `x_t + □_{l_t+2}`, except with probability `e^{-T/200}`. -/
theorem exists_good_copies (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar B : ℝ} (hcstar : 0 < cstar)
    (hB : 0 < B) : ∃ (Δ₀ : ℕ) (γ₀ : ℝ), 0 < γ₀ ∧ ∀ γ (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ → ∀ Δ : ℕ, Δ₀ ≤ Δ →
      ∀ (L : ℤ) (z : Fin d → ℤ) (T : ℕ) (l : Fin T → ℤ), (∀ t, l t = L + (t + 1 : ℕ) * Δ) →
      ∃ μ : Measure ((ℤ → ShellField d) × (Fin T → ℤ → ShellField d)), IsProbabilityMeasure μ ∧
        μ.map Prod.fst = M.P.toMeasure ∧ (∀ t, μ.map (fun q ↦ q.2 t) = M.P.toMeasure) ∧
        ∀ (v : {v : ℝ // 0 < v}) (𝒜 : Fin T → Set (ℤ → ShellField d)), (∀ t, MeasurableSet (𝒜 t)) →
          (∀ t, 1 / 4 ≤ M.P.toMeasure (𝒜 t)) →
          μ {q | 6 * (Finset.univ.filter fun t ↦ q.2 t ∈ 𝒜 t ∧
            IsReplaced { M with nu := v.1, nu_pos := v.2 } B
              (latticePt (l t) (cellOf (l t) (latticePt L z))) (l t + 2) q.1 (q.2 t)).card < T} ≤
          ENNReal.ofReal (Real.exp (-((T : ℝ) / 200))) := by
  obtain ⟨Δ₀, jd, γ₀, hγ₀, hjd, hj, H⟩ := exists_replacement_event d hd hcstar hB
  refine ⟨Δ₀, γ₀, hγ₀, ?_⟩
  intro γ M hM hR hγ Δ hΔ L z T l hl
  have hlow : l = fun t : Fin T ↦ lowScale L 0 Δ (t.val + 1) := funext fun t ↦ by
    rw [hl, lowScale, sub_zero]
  obtain ⟨μ, hμ, hfst, hind, hsnd, hag⟩ :=
    qilowB_path_cutoff_resampling (T := T) M hM.2.2 L Δ jd z hj (by omega)
  refine ⟨μ, hμ, hfst, hsnd, fun v 𝒜 h𝒜 hp ↦ ?_⟩
  choose E hE hEr using fun t : Fin T ↦ H γ { M with nu := v.1, nu_pos := v.2 } hM hR hγ Δ hΔ
    (lowScale L 0 Δ t.val) (l t) (by rw [hl]; simp only [lowScale]; push_cast; ring) (latticePt L z)
  change ∀ t, M.P.toMeasure (E t) ≤ _ at hE
  -- the independent events
  have hm (t : Fin T) : Measurable (fun q : (ℤ → ShellField d) × (Fin T → ℤ → ShellField d) ↦ q.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  let G (t : Fin T) := 𝒜 t \ toMeasurable M.P.toMeasure (E t)
  have hGm (t : Fin T) : MeasurableSet (G t) := (h𝒜 t).diff (measurableSet_toMeasurable _ _)
  let F (t : Fin T) := (fun q : (ℤ → ShellField d) × (Fin T → ℤ → ShellField d) ↦ q.2 t) ⁻¹' G t
  have hFm (t : Fin T) : MeasurableSet (F t) := (hGm t).preimage (hm t)
  have hFi : iIndepSet F μ := (iIndepSet_iff_meas_biInter hFm).2 fun S ↦
    hind.measure_inter_preimage_eq_mul S fun t _ ↦ hGm t
  have hFp (t : Fin T) : 9 / 40 ≤ μ.real (F t) := by
    have h1 : μ (F t) = M.P.toMeasure (G t) := by rw [← hsnd t, Measure.map_apply (hm t) (hGm t)]
    have h2 : ENNReal.ofReal (9 / 40) ≤ M.P.toMeasure (G t) := by
      refine le_trans ?_ le_measure_sdiff
      rw [measure_toMeasurable]
      refine le_trans ?_ (tsub_le_tsub (hp t) (hE t))
      rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_sub _ (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    rw [measureReal_def, h1]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
  refine (measure_mono_ae ?_).trans (measure_card_lt_le hFm hFi hFp)
  have hrep := ae_all_iff.2 fun t ↦ ae_of_ae_map (hm t).aemeasurable ((hsnd t).symm ▸ hEr t)
  filter_upwards [ae_eqOn_coeffField M hfst hsnd hag, hrep] with q hω hη hq
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 6 (Finset.card_le_card
    (Finset.monotone_filter_right _ fun t _ ht ↦ ⟨ht.1, ?_⟩))) hq
  refine hη t q.1 ?_ fun h ↦ ht.2 (subset_toMeasurable _ _ h)
  subst hlow
  exact hω v.1 t

end ScalarMultifractal.One.Doubling
