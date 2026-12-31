module

public import IntermittentField.Inviscid.Balance.Lp.Pair
import IntermittentField.Inviscid.Balance.Flux.Mult
import IntermittentField.Inviscid.Balance.Stream
import IntermittentField.Inviscid.Bridge.Cutoff
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Measurability.Cutoff
import SpontaneousStochasticity.Endpoint.FrozenMultiplier

/-!
# The multiplier constant of Lemma 7.3 as a measurable random variable

`sections/07-inviscid.tex:206-211`. The constant `m` of `ivbalMultOK` is random. `ivbalGood M χ L` says that the
entries `a_{ij} = ∂_jχ 𝐤_0^{ji}` are bounded by `L` and `7γ/8`-Hölder with constant `L`, tested on a countable dense
set, so `{ivbalGood M χ L}` is measurable (`measurableSet_ivbalGood`); on it `ivbalMultOK M χ (C L)` holds
(`ivbalGood_multOK`), and it exhausts the regularity event (`ivbalGood_prob`: `ℙ(ivbalGood M χ L) → 1`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology SpontaneousStochasticity
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `a_{ij}(x) = ∂_jχ(x) 𝐤_0^{ji}(x)`. -/
@[expose] noncomputable def ivbalEntry (χ : Vec d → ℝ) (ω : ℤ → ShellField d) (i j : Fin d) (x : Vec d) : ℝ :=
  fderiv ℝ χ x (basisVec j) * coeffField 0 0 ω x j i

/-- The entries `a_{ij}` are bounded by `L` and `7γ/8`-Hölder with constant `L`, tested on a countable dense set. -/
@[expose] def ivbalGood (M : ABKModel d) (χ : Vec d → ℝ) (L : ℝ) (ω : ℤ → ShellField d) : Prop :=
  ∀ (p q : ℕ) (i j : Fin d), |ivbalEntry χ ω i j (TopologicalSpace.denseSeq (Vec d) p)| ≤ L ∧
    |ivbalEntry χ ω i j (TopologicalSpace.denseSeq (Vec d) q) - ivbalEntry χ ω i j (TopologicalSpace.denseSeq (Vec d) p)| ≤
      L * vecNorm (TopologicalSpace.denseSeq (Vec d) q - TopologicalSpace.denseSeq (Vec d) p) ^ (7 * M.gamma / 8)

omit [NeZero d] in
theorem ivbalEntry_continuous {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (ω : ℤ → ShellField d) (i j : Fin d) :
    Continuous (ivbalEntry χ ω i j) :=
  ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
    ((continuous_coeffField (d := d) 0 0 ω).matrix_elem j i)

omit [NeZero d] in
theorem measurableSet_ivbalGood (M : ABKModel d) (χ : Vec d → ℝ) (L : ℝ) :
    MeasurableSet {ω | ivbalGood M χ L ω} := by
  have hm (x : Vec d) (i j : Fin d) : Measurable fun ω : ℤ → ShellField d ↦ ivbalEntry χ ω i j x :=
    measurable_const.mul ((measurable_apply_entry x j i).comp (measurable_coeffField 0 0))
  have : {ω | ivbalGood M χ L ω} = ⋂ (p : ℕ) (q : ℕ) (i : Fin d) (j : Fin d),
      {ω | |ivbalEntry χ ω i j (TopologicalSpace.denseSeq (Vec d) p)| ≤ L} ∩
      {ω | |ivbalEntry χ ω i j (TopologicalSpace.denseSeq (Vec d) q) -
        ivbalEntry χ ω i j (TopologicalSpace.denseSeq (Vec d) p)| ≤
        L * vecNorm (TopologicalSpace.denseSeq (Vec d) q - TopologicalSpace.denseSeq (Vec d) p) ^ (7 * M.gamma / 8)} := by
    ext ω; simp only [ivbalGood, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [this]
  exact MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun j ↦ (measurableSet_le (hm _ i j).abs measurable_const).inter
      (measurableSet_le ((hm _ i j).sub (hm _ i j)).abs measurable_const)

/-- On `ivbalGood M χ L`, the multiplier property holds with constant `C L` (`C` depends on `γ` only). -/
theorem ivbalGood_multOK (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {χ : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) χ → ∀ {L : ℝ} {ω : ℤ → ShellField d},
      ivbalGood M χ L ω → ivbalMultOK M χ (C * L) ω := by
  obtain ⟨C, hC, hmul⟩ := Endpoint.exists_hasSobolevNormLE_multiplier (d := d) (θ := 3 * M.gamma / 4)
    (β := 7 * M.gamma / 8) (by linarith [hγ.1]) (by linarith [hγ.1]) (by linarith [hγ.2])
  refine ⟨C, hC, fun {χ} hχ L ω hg ↦ ⟨mul_nonneg hC ((abs_nonneg _).trans (hg 0 0 0 0).1), fun i j f B hf ↦ ?_⟩⟩
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hg 0 0 0 0).1
  have hden : Dense (Set.range (TopologicalSpace.denseSeq (Vec d))) := TopologicalSpace.denseRange_denseSeq _
  have hb : ∀ x, ‖ivbalEntry χ ω i j x‖ ≤ L := by
    have : IsClosed {x | ‖ivbalEntry χ ω i j x‖ ≤ L} :=
      isClosed_le (ivbalEntry_continuous hχ ω i j).norm continuous_const
    have h := this.closure_subset_iff.2 (Set.range_subset_iff.2 fun p ↦ (by simpa using (hg p 0 i j).1))
    intro x; exact h (by rw [hden.closure_eq]; trivial)
  have hh : ∀ x y, ‖ivbalEntry χ ω i j y - ivbalEntry χ ω i j x‖ ≤ L * vecNorm (y - x) ^ (7 * M.gamma / 8) := by
    set e := ivbalEntry χ ω i j with he
    set T : Set (Vec d × Vec d) := {z | ‖e z.2 - e z.1‖ - L * vecNorm (z.2 - z.1) ^ (7 * M.gamma / 8) ≤ 0} with hT
    have hc : Continuous fun z : Vec d × Vec d ↦ ‖e z.2 - e z.1‖ - L * vecNorm (z.2 - z.1) ^ (7 * M.gamma / 8) :=
      ((((ivbalEntry_continuous hχ ω i j).comp continuous_snd).sub
        ((ivbalEntry_continuous hχ ω i j).comp continuous_fst)).norm).sub (continuous_const.mul
          ((Real.continuous_rpow_const (by linarith [hγ.1])).comp
            ((PiLp.continuous_toLp 2 _).norm.comp (continuous_snd.sub continuous_fst))))
    have hTc : IsClosed T := isClosed_le hc continuous_const
    have hsub : Set.range (fun pq : ℕ × ℕ ↦ (TopologicalSpace.denseSeq (Vec d) pq.1,
        TopologicalSpace.denseSeq (Vec d) pq.2)) ⊆ T := by
      rintro _ ⟨pq, rfl⟩
      exact sub_nonpos.2 (by rw [Real.norm_eq_abs]; exact (hg pq.1 pq.2 i j).2)
    have hd : Dense (Set.range (fun pq : ℕ × ℕ ↦ (TopologicalSpace.denseSeq (Vec d) pq.1,
        TopologicalSpace.denseSeq (Vec d) pq.2))) :=
      (TopologicalSpace.denseRange_denseSeq _).prodMap (TopologicalSpace.denseRange_denseSeq _)
    intro x y
    have h2 : (x, y) ∈ T := closure_minimal hsub hTc (by rw [hd.closure_eq]; trivial)
    exact sub_nonpos.1 h2
  have := (hmul (fun x ↦ ivbalEntry χ ω i j x) L hL0 (ivbalEntry_continuous hχ ω i j) hb
    (fun x y ↦ by simpa [vecNorm] using hh (WithLp.ofLp x) (WithLp.ofLp y)) f B).1 hf
  simpa [ivbalEntry, mul_assoc] using this

omit [NeZero d] in
/-- **`ℙ(ivbalGood M χ n) → 1`**. -/
theorem ivbalGood_prob {γ cstar : ℝ} (M : ABKModel d) (hM : IsShellModel M γ cstar) (hc : 0 < cstar)
    (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32) {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcs : HasCompactSupport χ)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ n : ℕ, M.P.toMeasure {ω | ivbalGood M χ n ω}ᶜ ≤ ε := by
  have hprop := ivbridge_regEvent_properties M hM hc
  set S : ℕ → Set (ℤ → ShellField d) := fun n ↦ {ω | ivbalGood M χ (n : ℝ) ω}ᶜ with hS
  have hanti : Antitone S := fun n m hnm ω hω hm ↦ hω fun p q i j ↦
    ⟨(hm p q i j).1.trans (by exact_mod_cast hnm), (hm p q i j).2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) (by unfold vecNorm; positivity))⟩
  have ht := tendsto_measure_iInter_atTop (μ := M.P.toMeasure) (s := S)
    (fun n ↦ (measurableSet_ivbalGood M χ n).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have h0 : M.P.toMeasure (⋂ n, S n) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) ((prob_compl_eq_zero_iff hprop.1).2 hprop.2.1)
    by_contra hreg
    have hζ j : ContDiff ℝ 1 fun x ↦ fderiv ℝ χ x (basisVec j) :=
      ((hχ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)
    have hζc j : HasCompactSupport fun x ↦ fderiv ℝ χ x (basisVec j) := hcs.fderiv_apply ℝ _
    choose L hL0 hLb hLh using fun j ↦ ivbal_cutoff_multiplier M hγ (not_not.1 hreg) (β := 7 * M.gamma / 8)
      (by linarith [hγ.1]) (by linarith [hγ.1]) (hζ j) (hζc j)
    have hle j : L j ≤ ∑ k, L k := Finset.single_le_sum (f := L) (fun k _ ↦ hL0 k) (Finset.mem_univ j)
    have hn := Nat.le_ceil (∑ k, L k)
    have hn : ivbalGood M χ (⌈∑ k, L k⌉₊ : ℝ) ω := fun p q i j ↦ by
      refine ⟨?_, ?_⟩
      · have := hLb j (TopologicalSpace.denseSeq (Vec d) p) j i
        rw [Real.norm_eq_abs] at this
        exact this.trans ((hle j).trans hn)
      · have := hLh j (TopologicalSpace.denseSeq (Vec d) p) (TopologicalSpace.denseSeq (Vec d) q) j i
        rw [Real.norm_eq_abs] at this
        exact this.trans (mul_le_mul_of_nonneg_right ((hle j).trans hn) (by unfold vecNorm; positivity))
    exact (Set.mem_iInter.1 hω ⌈∑ k, L k⌉₊) hn
  rw [h0] at ht
  exact ((ht.eventually (gt_mem_nhds hε)).exists).imp fun n hn ↦ hn.le

end IntermittentField
