module

public import AnomalousScaling.Prelim.Shared.ShellSigma
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Prod
import AnomalousScaling.FirstOrder.Decoupling.Resample
import AnomalousScaling.LocalStability.Meas.CondExp
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The martingale differences of one shell each

AZ Step 1 of the proof of Theorem `t.decoupling` (`sections/13-first-order.tex:530-541`), for a
function `f` of the shells of scales in `(a, c]`: with `F_k = E[f | j_{a+1}, …, j_k]`, the
differences `F_k - F_{k-1}` add up to `f - E f`, the `L⁴` norm of the difference of the shell `k`
is at most that of the change of `f` under the resampling of `j_k`, and it is orthogonal to every
function which does not depend on `j_k`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

private theorem dec_holder : ENNReal.HolderConjugate (4 / 3) 4 := by
  refine ENNReal.holderConjugate_iff.2 ?_
  rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp)), ← one_div,
    ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by simp) (by simp)]

private theorem dec_one_le : (1 : ℝ≥0∞) ≤ 4 / 3 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
  norm_num

/-- Jensen in the second variable: the `L⁴` norm of an average is at most the `L⁴` norm on the
product. -/
private theorem dec_eLpNorm_integral_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [SFinite μ] [IsProbabilityMeasure ν] {F : Ω × Ω' → ℝ}
    (hF : StronglyMeasurable F) :
    eLpNorm (fun ω ↦ ∫ ω', F (ω, ω') ∂ν) 4 μ ≤ eLpNorm F 4 (μ.prod ν) := by
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by simp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)
      hF.integral_prod_right'.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hF.aestronglyMeasurable, h4,
    lintegral_prod _ (hF.enorm.pow_const _).aemeasurable]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ?_) (by positivity)
  have hm : AEStronglyMeasurable (fun ω' ↦ F (ω, ω')) ν :=
    (hF.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have h1 : ‖∫ ω', F (ω, ω') ∂ν‖ₑ ≤ eLpNorm (fun ω' ↦ F (ω, ω')) 4 ν := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm hm]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hm, h4] at h1
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul]
  norm_num

/-- **The martingale differences of the shells.** Let `f` be a function of the shells in `(a, c]`
with finite `L⁴` changes under the resampling of each of them, `g ∈ L^{4/3}`, and `g'_k ∈ L^{4/3}`
independent of `j_k`. Then `f - E f ∈ L⁴`, with norm at most the sum of the changes, and
`|E[g (f - E f)]| ≤ ∑_k ‖g - g'_k‖_{4/3} ‖f - f^{(k)}‖_4`. -/
theorem dec_martingale (M : ABKModel d) {a c : ℤ} (hac : a ≤ c)
    {f g : (ℤ → ShellField d) → ℝ} (g' : ℤ → (ℤ → ShellField d) → ℝ)
    (hfm : StronglyMeasurable[shellsSigma d (Set.Ioc a c)] f) (hf : Integrable f M.P.toMeasure)
    (hR : ∀ k ∈ Finset.Ioc a c,
      eLpNorm (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
        f x.1 - f (Function.update x.1 k (x.2 k))) 4 (M.P.toMeasure.prod M.P.toMeasure) ≠ ⊤)
    (hg : MemLp g (4 / 3) M.P.toMeasure)
    (hg' : ∀ k ∈ Finset.Ioc a c, MemLp (g' k) (4 / 3) M.P.toMeasure)
    (hinv : ∀ k ∈ Finset.Ioc a c, ∀ ω j, g' k (Function.update ω k j) = g' k ω) :
    MemLp (fun ω ↦ f ω - ∫ ω', f ω' ∂M.P.toMeasure) 4 M.P.toMeasure ∧
    eLpNorm (fun ω ↦ f ω - ∫ ω', f ω' ∂M.P.toMeasure) 4 M.P.toMeasure ≤
      ∑ k ∈ Finset.Ioc a c, eLpNorm (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
        f x.1 - f (Function.update x.1 k (x.2 k))) 4 (M.P.toMeasure.prod M.P.toMeasure) ∧
    |∫ ω, g ω * (f ω - ∫ ω', f ω' ∂M.P.toMeasure) ∂M.P.toMeasure| ≤
      ∑ k ∈ Finset.Ioc a c, (eLpNorm (g - g' k) (4 / 3) M.P.toMeasure).toReal *
        (eLpNorm (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
          f x.1 - f (Function.update x.1 k (x.2 k))) 4
          (M.P.toMeasure.prod M.P.toMeasure)).toReal := by
  classical
  have := dec_holder
  set μ := M.P.toMeasure with hμ
  set ℱ : ℤ → MeasurableSpace (ℤ → ShellField d) := fun k ↦ shellsSigma d (Set.Iic k) with hℱ
  have hle : ∀ k, ℱ k ≤ MeasurableSpace.pi := fun k ↦ shellsSigma_le_pi _
  have hmono : ∀ k l : ℤ, k ≤ l → ℱ k ≤ ℱ l := fun k l h ↦
    biSup_mono fun _ hj ↦ le_trans (Set.mem_Iic.1 hj) h
  have hfs : StronglyMeasurable f := hfm.mono (shellsSigma_le_pi _)
  set F : ℤ → (ℤ → ShellField d) → ℝ := fun k ↦ μ[f | ℱ k] with hF
  have htop : F c = f := condExp_of_stronglyMeasurable (hle c)
    (hfm.mono (biSup_mono fun _ hj ↦ (Set.mem_Ioc.1 hj).2)) hf
  have hbot : F a =ᵐ[μ] fun _ ↦ ∫ ω', f ω' ∂μ :=
    condExp_indep_eq (m₁ := shellsSigma d (Set.Ioc a c)) (m₂ := ℱ a) (shellsSigma_le_pi _)
      (hle a) hfm (indep_shellsSigma M (Set.Iic_disjoint_Ioc le_rfl).symm)
  -- the average over the shell `k` of a measurable function does not see that shell
  have havg : ∀ (k : ℤ) (h : (ℤ → ShellField d) → ℝ), StronglyMeasurable h →
      StronglyMeasurable[shellsSigma d {k}ᶜ] fun ω ↦ ∫ ω', h (Function.update ω k (ω' k)) ∂μ := by
    intro k h hh
    have e : ∀ ω ω' : ℤ → ShellField d, decMerge ({k}ᶜ : Set ℤ)ᶜ (ω, ω') =
        Function.update ω k (ω' k) := by
      intro ω ω'
      funext j
      by_cases hj : j = k
      · subst hj
        simp [decMerge]
      · simp [decMerge, hj]
    simpa only [e] using stronglyMeasurable_integral_decMerge M ({k}ᶜ : Set ℤ) hh
  have hpres : ∀ k : ℤ, MeasurePreserving
      (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ Function.update x.1 k (x.2 k))
      (μ.prod μ) μ := by
    intro k
    have e : (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦ Function.update x.1 k (x.2 k)) =
        decMerge ({k} : Set ℤ) := by
      funext x j
      by_cases hj : j = k
      · subst hj
        simp [decMerge]
      · simp [decMerge, hj]
    rw [e]
    exact measurePreserving_decMerge M _
  -- a function independent of the shell `k` has the same conditional means before and after it
  have hstep : ∀ (k : ℤ) (h : (ℤ → ShellField d) → ℝ),
      StronglyMeasurable[shellsSigma d {k}ᶜ] h → Integrable h μ →
      μ[h | ℱ k] =ᵐ[μ] μ[h | ℱ (k - 1)] := by
    intro k h hh hhi
    refine AnomalousScaling.LocalStability.condExp_ae_eq_condExp_of_indep_sup (𝒞 := shellsSigma d (Set.Ioi k))
      (hmono _ _ (by omega)) (hle k) (shellsSigma_le_pi _)
      (indep_shellsSigma M (Set.Iic_disjoint_Ioi le_rfl).symm) (hh.mono ?_) hhi
    refine iSup₂_le fun j hj ↦ ?_
    rcases lt_or_gt_of_ne (show j ≠ k from hj) with hlt | hgt
    · exact le_sup_of_le_left (comap_le_shellsSigma (Set.mem_Iic.2 (by omega)))
    · exact le_sup_of_le_right (comap_le_shellsSigma (Set.mem_Ioi.2 hgt))
  have hd : ∀ k ∈ Finset.Ioc a c, eLpNorm (F k - F (k - 1)) 4 μ ≤
      eLpNorm (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
        f x.1 - f (Function.update x.1 k (x.2 k))) 4 (μ.prod μ) := by
    intro k _
    set G : (ℤ → ShellField d) → ℝ := fun ω ↦ ∫ ω', f (Function.update ω k (ω' k)) ∂μ with hG
    have hfu : Integrable (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
        f (Function.update x.1 k (x.2 k))) (μ.prod μ) := (hpres k).integrable_comp_of_integrable hf
    have hGi : Integrable G μ := hfu.integral_prod_left
    have hGm : StronglyMeasurable[shellsSigma d {k}ᶜ] G := havg k f hfs
    have hGF : μ[G | ℱ (k - 1)] =ᵐ[μ] F (k - 1) := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (hle _) hf
        (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
        stronglyMeasurable_condExp.aestronglyMeasurable
      have hsm : MeasurableSet s := hle _ s hs
      rw [setIntegral_condExp (hle _) hGi hs, ← integral_indicator hsm,
        ← integral_indicator hsm]
      have hinvs : ∀ x : (ℤ → ShellField d) × (ℤ → ShellField d),
          s.indicator f (Function.update x.1 k (x.2 k)) =
            s.indicator (fun ω ↦ f (Function.update x.1 k (x.2 k))) x.1 := by
        intro x
        have h : (Function.update x.1 k (x.2 k) ∈ s) = (x.1 ∈ s) := by
          let : MeasurableSpace (ℤ → ShellField d) := ℱ (k - 1)
          exact dec_eq_of_measurable_shellsSigma (S := Set.Iic (k - 1))
            (measurableSet_setOfPred.1 hs) fun j hj ↦
              Function.update_of_ne (by rw [Set.mem_Iic] at hj; omega) _ _
        by_cases hx : x.1 ∈ s
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h ▸ hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (h ▸ hx)]
      calc ∫ ω, s.indicator G ω ∂μ
          = ∫ ω, ∫ ω', s.indicator f (Function.update ω k (ω' k)) ∂μ ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only
            rw [integral_congr_ae (ae_of_all _ fun ω' ↦ hinvs (ω, ω'))]
            by_cases hω : ω ∈ s <;> simp [hω, hG]
        _ = ∫ x, s.indicator f (Function.update x.1 k (x.2 k)) ∂μ.prod μ :=
            integral_integral ((hpres k).integrable_comp_of_integrable (hf.indicator hsm))
        _ = ∫ ω, s.indicator f ω ∂μ := by
            conv_rhs => rw [← (hpres k).map_eq]
            exact (integral_map (hpres k).measurable.aemeasurable
              (by rw [(hpres k).map_eq]; exact (hf.indicator hsm).1)).symm
    have hdk : F k - F (k - 1) =ᵐ[μ] μ[f - G | ℱ k] := by
      filter_upwards [condExp_sub hf hGi (ℱ k), hstep k G hGm hGi, hGF] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3]
    rw [eLpNorm_congr_ae hdk]
    refine (eLpNorm_condExp_le_eLpNorm _ (by norm_num)).trans ?_
    have hfG : f - G =ᵐ[μ] fun ω ↦ ∫ ω', (f ω - f (Function.update ω k (ω' k))) ∂μ := by
      filter_upwards [hfu.prod_right_ae] with ω hω
      rw [integral_sub (integrable_const _) hω, integral_const, probReal_univ, one_smul]
      rfl
    rw [eLpNorm_congr_ae hfG]
    exact dec_eLpNorm_integral_le (μ := μ) (ν := μ)
      (F := fun x ↦ f x.1 - f (Function.update x.1 k (x.2 k)))
      ((hfs.comp_measurable measurable_fst).sub (hfs.comp_measurable (hpres k).measurable))
  -- telescoping
  have htel : (fun ω ↦ f ω - ∫ ω', f ω' ∂μ) =ᵐ[μ] ∑ k ∈ Finset.Ioc a c, (F k - F (k - 1)) := by
    have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Ioc a (a + n), (F k - F (k - 1)) = F (a + n) - F a := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : Finset.Ioc a (a + (n + 1 : ℕ)) =
            insert (a + (n + 1 : ℕ)) (Finset.Ioc a (a + n)) := by
          ext j
          simp only [Finset.mem_insert, Finset.mem_Ioc]
          omega
        rw [e, Finset.sum_insert (by simp), ih,
          show a + ((n + 1 : ℕ) : ℤ) - 1 = a + n by push_cast; ring]
        abel
    have h := hsum (c - a).toNat
    rw [show a + ((c - a).toNat : ℤ) = c by omega] at h
    rw [h, htop]
    filter_upwards [hbot] with ω hω
    rw [Pi.sub_apply, hω]
  have hdm : ∀ k ∈ Finset.Ioc a c, MemLp (F k - F (k - 1)) 4 μ := fun k hk ↦
    (hd k hk).trans_lt (hR k hk).lt_top
  have hfc : MemLp (fun ω ↦ f ω - ∫ ω', f ω' ∂μ) 4 μ :=
    (memLp_finsetSum' _ hdm).ae_eq htel.symm
  have hf4 : MemLp f 4 μ := by
    have h := hfc.add (memLp_const (∫ ω', f ω' ∂μ))
    have e : ((fun ω ↦ f ω - ∫ ω', f ω' ∂μ) + fun _ ↦ ∫ ω', f ω' ∂μ) = f :=
      funext fun ω ↦ sub_add_cancel _ _
    rwa [e] at h
  have hF4 : ∀ k, MemLp (F k) 4 μ := fun k ↦ hf4.condExp (by norm_num)
  refine ⟨hfc, ?_, ?_⟩
  · rw [eLpNorm_congr_ae htel]
    exact (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum hd)
  have hint : ∀ (h : (ℤ → ShellField d) → ℝ), MemLp h (4 / 3) μ →
      ∀ u : (ℤ → ShellField d) → ℝ, MemLp u 4 μ → Integrable (h * u) μ :=
    fun h hh u hu ↦ hh.integrable_mul hu
  have horth : ∀ k ∈ Finset.Ioc a c, ∫ ω, g' k ω * (F k - F (k - 1)) ω ∂μ = 0 := by
    intro k hk
    have hg1 : Integrable (g' k) μ := (hg' k hk).integrable dec_one_le
    -- a version of `g' k` which is measurable without the shell `k`
    set h₀ := (hg' k hk).aestronglyMeasurable.aemeasurable.mk (g' k)
    have h₀m : Measurable h₀ := (hg' k hk).aestronglyMeasurable.aemeasurable.measurable_mk
    have h₀e : g' k =ᵐ[μ] h₀ := (hg' k hk).aestronglyMeasurable.aemeasurable.ae_eq_mk
    set h₁ : (ℤ → ShellField d) → ℝ := fun ω ↦ ∫ ω', h₀ (Function.update ω k (ω' k)) ∂μ with hh₁
    have h₁m : StronglyMeasurable[shellsSigma d {k}ᶜ] h₁ := havg k h₀ h₀m.stronglyMeasurable
    have h₁e : g' k =ᵐ[μ] h₁ := by
      have h := Measure.ae_ae_of_ae_prod ((hpres k).quasiMeasurePreserving.ae h₀e)
      filter_upwards [h] with ω hω
      have e : ∫ ω', h₀ (Function.update ω k (ω' k)) ∂μ = ∫ _, g' k ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hω] with ω' hω'
        rw [← hω', hinv k hk]
      rw [hh₁]
      dsimp only
      rw [e, integral_const, probReal_univ, one_smul]
    have h₁L : MemLp h₁ (4 / 3) μ := (hg' k hk).ae_eq h₁e
    have h₁i : Integrable h₁ μ := hg1.congr h₁e
    set H := μ[h₁ | ℱ (k - 1)]
    have hHk : μ[h₁ | ℱ k] =ᵐ[μ] H := hstep k h₁ h₁m h₁i
    have hHL : MemLp H (4 / 3) μ := h₁L.condExp dec_one_le
    have e1 : ∫ ω, (h₁ * F k) ω ∂μ = ∫ ω, (H * F k) ω ∂μ := by
      rw [← integral_condExp (hle k) (f := h₁ * F k)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_right (m := ℱ k) (μ := μ)
        (f := h₁) (g := F k) stronglyMeasurable_condExp (hint _ h₁L _ (hF4 k)) h₁i,
        hHk] with ω h1 h2
      rw [h1, Pi.mul_apply, Pi.mul_apply, h2]
    have e2 : ∫ ω, (H * F k) ω ∂μ = ∫ ω, (H * F (k - 1)) ω ∂μ := by
      rw [← integral_condExp (hle (k - 1)) (f := H * F k)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ (k - 1)) (μ := μ)
        (f := H) (g := F k) stronglyMeasurable_condExp (hint _ hHL _ (hF4 k)) integrable_condExp,
        condExp_condExp_of_le (μ := μ) (f := f) (hmono (k - 1) k (by omega)) (hle k)] with ω h1 h2
      rw [h1, Pi.mul_apply, Pi.mul_apply, h2]
    have e3 : ∫ ω, (h₁ * F (k - 1)) ω ∂μ = ∫ ω, (H * F (k - 1)) ω ∂μ := by
      rw [← integral_condExp (hle (k - 1)) (f := h₁ * F (k - 1))]
      refine integral_congr_ae ?_
      exact condExp_mul_of_stronglyMeasurable_right (m := ℱ (k - 1)) (μ := μ)
        (f := h₁) (g := F (k - 1)) stronglyMeasurable_condExp
        (hint _ h₁L _ (hF4 (k - 1))) h₁i
    have e0 : ∫ ω, g' k ω * (F k - F (k - 1)) ω ∂μ =
        ∫ ω, ((h₁ * F k) ω - (h₁ * F (k - 1)) ω) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [h₁e] with ω hω
      rw [hω, Pi.sub_apply, mul_sub]
      rfl
    rw [e0, integral_sub (hint _ h₁L _ (hF4 k)) (hint _ h₁L _ (hF4 (k - 1))), e1, e2, e3,
      sub_self]
  have hsplit : ∫ ω, g ω * (f ω - ∫ ω', f ω' ∂μ) ∂μ =
      ∑ k ∈ Finset.Ioc a c, ∫ ω, (g - g' k) ω * (F k - F (k - 1)) ω ∂μ := by
    have h1 : ∫ ω, g ω * (f ω - ∫ ω', f ω' ∂μ) ∂μ =
        ∫ ω, ∑ k ∈ Finset.Ioc a c, g ω * (F k - F (k - 1)) ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [htel] with ω hω
      rw [hω, Finset.sum_apply, Finset.mul_sum]
    have hi : ∀ k ∈ Finset.Ioc a c, Integrable (fun ω ↦ g ω * (F k - F (k - 1)) ω) μ :=
      fun k hk ↦ hint _ hg _ (hdm k hk)
    rw [h1, integral_finsetSum _ hi]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have e : (fun ω ↦ (g - g' k) ω * (F k - F (k - 1)) ω) =
        fun ω ↦ g ω * (F k - F (k - 1)) ω - g' k ω * (F k - F (k - 1)) ω :=
      funext fun ω ↦ by rw [Pi.sub_apply, sub_mul]
    have i1 : Integrable (fun ω ↦ g ω * (F k - F (k - 1)) ω) μ := hint _ hg _ (hdm k hk)
    have i2 : Integrable (fun ω ↦ g' k ω * (F k - F (k - 1)) ω) μ :=
      hint _ (hg' k hk) _ (hdm k hk)
    rw [e, integral_sub i1 i2, horth k hk, sub_zero]
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hu : MemLp (g - g' k) (4 / 3) μ := hg.sub (hg' k hk)
  have h1 : ‖∫ ω, (g - g' k) ω * (F k - F (k - 1)) ω ∂μ‖ₑ ≤
      eLpNorm (g - g' k) (4 / 3) μ * eLpNorm (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
        f x.1 - f (Function.update x.1 k (x.2 k))) 4 (μ.prod μ) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm (f := fun ω ↦ (g - g' k) ω * (F k - F (k - 1)) ω)
      (hu.aestronglyMeasurable.mul (hdm k hk).aestronglyMeasurable)]
    refine le_trans ?_ (mul_le_mul' le_rfl (hd k hk))
    exact eLpNorm_smul_le_mul_eLpNorm (p := 4 / 3) (q := 4) (r := 1) hu.aestronglyMeasurable
      (hdm k hk).aestronglyMeasurable
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top (hR k hk)) h1
  rwa [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul] at h2

end AnomalousScaling.FirstOrder
