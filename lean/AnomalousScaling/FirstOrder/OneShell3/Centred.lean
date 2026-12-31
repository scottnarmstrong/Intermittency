module

public import AnomalousScaling.FirstOrder.OneShell12.CentredSolution
public import AnomalousScaling.FirstOrder.OneShell3.Data
public import AnomalousScaling.FirstOrder.OneShell3.Probability
import AnomalousScaling.FirstOrder.OneShell12.ForcingMeasurable
import AnomalousScaling.FirstOrder.OneShell12.SolutionFamily
import AnomalousScaling.FirstOrder.OneShellA.Family
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.LocalStability.Meas.Field
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.TwoLevel.B3.Equations
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The centred forcing of `c_k`

AZ proof of Proposition `p.oneshell`(b), Step 3 (`sections/13-first-order.tex:340-356`). The forcing
of `c_k` pairs the shell `j_k` with the solutions for `a'_m`, and the copy `j'_k` with the solutions
for `a''_m`; in each pair the shell is independent of the solution, so `(e.fo.centred)` applies.
The bound holds on every event of the shells other than `k`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling.TwoLevel (partitionForcing)
open Homogenization.Book.Ch02 (vecNorm)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- On an event of the shells other than `k`, the shells `j_k` and `j'_k` keep their law. -/
theorem os3_map_restrict (M : ABKModel d) (k : ℤ) {B : Set ({i : ℤ // i ≠ k} → ShellField d)}
    (hB : MeasurableSet B) :
    let P := M.P.toMeasure
    let ν := P.map fun ω : ℤ → ShellField d ↦ ω k
    let A : Set (ℤ → ShellField d) := (fun ω (i : {i : ℤ // i ≠ k}) ↦ ω i) ⁻¹' B
    let Q := (P.restrict A).prod (ν.prod ν)
    Q.map (fun p ↦ p.1 k) = P A • ν ∧ Q.map (fun p ↦ p.2.1) = P A • ν := by
  intro P ν A Q
  have hk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
  refine ⟨?_, ?_⟩
  · have h1 : Q.map (fun p ↦ p.1 k) = (P.restrict A).map fun ω ↦ ω k := by
      change Q.map ((fun ω : ℤ → ShellField d ↦ ω k) ∘ Prod.fst) = _
      rw [← Measure.map_map hk measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    rw [h1]
    ext v hv
    rw [Measure.map_apply hk hv, Measure.restrict_apply (hk hv), Measure.smul_apply,
      Measure.map_apply hk hv, smul_eq_mul, Set.inter_comm]
    exact (os3_indepFun_shells M k).measure_inter_preimage_eq_mul B v hB hv
  · change Q.map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
      Measure.restrict_apply_univ, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ, one_smul]

/-- The four pieces of the forcing of `c_k` on `Ω_k`. -/
theorem os3_centred (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar)
    (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar) {s : ℝ}
    (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar γ₀ : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ 0 < γ₀ ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = AnomalousScaling.blockLength κ γ → ∀ (n L' L m : ℤ), m - L = h → L - L' = j * h →
      n + 2 ≤ L' → ∀ k : ℤ, L < k → k ≤ m → ∀ e : Fin d,
      let x₀ := latticePt n (0 : Fin d → ℤ)
      let σ : ℝ := sigmaBar M L'
      let P := M.P.toMeasure
      let ν := P.map fun ω : ℤ → ShellField d ↦ ω k
      ∀ u₁ u₂ : (ℤ → ShellField d) × ShellField d × ShellField d → H1Function (cube x₀ m),
        (∀ p, IsDivFormWeakSolutionOn (os3Eta M L m k p 1) (cube x₀ m) (u₁ p) 0 ∧
          ∃ z : H10Function (cube x₀ m), z.toH1Function.toFun =ᵐ[volume.restrict (cube x₀ m)]
            fun y ↦ (u₁ p).toFun y - vecDot (basisVec e) y) →
        (∀ p, IsDivFormWeakSolutionOn (os3Eta M L m k p 2) (cube x₀ m) (u₂ p) 0 ∧
          ∃ z : H10Function (cube x₀ m), z.toH1Function.toFun =ᵐ[volume.restrict (cube x₀ m)]
            fun y ↦ (u₂ p).toFun y - vecDot (basisVec e) y) →
      ∀ E : Set ((ℤ → ShellField d) × ShellField d × ShellField d), MeasurableSet E →
        (∀ p ∈ E, ∀ b : Fin 4, b = 1 ∨ b = 2 → IsFoGood s σ L' (εbar / (2 * j * h))
          (fun _ : Unit ↦ x₀) (fun _ ↦ m) (fun _ ↦ os3Eta M L m k p b)) →
      let q := fun p ↦
        foNegForcing σ x₀ m (partitionForcing (p.1 k) k x₀ m (u₁ p).toFun) +
          foNegForcing σ x₀ m
            (partitionForcing (p.1 k) k x₀ m fun y ↦ vecDot (basisVec e) y) +
        foNegForcing σ x₀ m (partitionForcing p.2.1 k x₀ m (u₂ p).toFun) +
          foNegForcing σ x₀ m
            (partitionForcing p.2.1 k x₀ m fun y ↦ vecDot (basisVec e) y)
      Measurable (E.indicator q) ∧
        ∀ B : Set ({i : ℤ // i ≠ k} → ShellField d), MeasurableSet B →
          let A : Set (ℤ → ShellField d) := (fun ω (i : {i : ℤ // i ≠ k}) ↦ ω i) ⁻¹' B
          eLpNorm (E.indicator q) 4 ((P.restrict A).prod (ν.prod ν)) ≤
            ENNReal.ofReal (C * √γ * √(1 + (((m - k).toNat : ℕ) : ℝ)) *
              (3 : ℝ) ^ (-(((m - k).toNat : ℕ) : ℝ) / 4)) * P A ^ (1 / 4 : ℝ) := by
  obtain ⟨Cs, εs, γs, hCs, hεs, hεs1, hγs, Hs⟩ :=
    exists_foCondNorm_negForcing_solution_le d hd hc hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Cl, γl, hCl, hγl, Hl⟩ := exists_foCondNorm_negForcing_linear_le d hc hκ hκ1 Nstar
  refine ⟨2 * Cs + 2 * Cl, εs, min γs γl, by positivity, hεs, hεs1, lt_min hγs hγl, ?_⟩
  intro M γ hM hγ h hh n L' L m hmL hLL hn k hLk hkm e x₀ σ P ν u₁ u₂ hu₁ hu₂ E hE hgood q
  have hk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
  set Q := P.prod (ν.prod ν) with hQ
  have hjh : (0 : ℤ) ≤ j * h := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hL'k : L' < k := by omega
  have hmL' : m - L' = (j + 1) * h := by
    rw [show m - L' = (m - L) + (L - L') by ring, hmL, hLL]
    ring
  have hkN : |k - L'| ≤ Nstar * h := by
    rw [abs_of_nonneg (by omega)]
    have : ((j : ℤ) + 1) * h ≤ Nstar * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Int.natCast_nonneg _)
    omega
  have hx₀ : ∃ z : Fin d → ℤ, x₀ = latticePt (L' - 2) z :=
    ⟨0, by funext a; simp [x₀, latticePt]⟩
  have hV := (compare_cube_domain x₀ m).1
  have hVd := cube_isDomain (d := d) x₀ m
  let mΩ : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d) := inferInstance
  -- the two conditionings
  let R := fun (ω : ℤ → ShellField d) (i : {i : ℤ // i ≠ k}) ↦ ω i
  have hR : Measurable R := Measurable.of_eval fun i ↦ measurable_pi_apply _
  let π₁ := fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦ (R p.1, p.2)
  let π₂ := fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦ (p.1, p.2.2)
  have hπ₁ : Measurable π₁ := (hR.comp measurable_fst).prodMk measurable_snd
  have hπ₂ : Measurable π₂ := measurable_fst.prodMk measurable_snd.snd
  have hK₁ : Measurable fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦ p.1 k :=
    hk.comp measurable_fst
  have hK₂ : Measurable fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦ p.2.1 :=
    measurable_snd.fst
  have hind₁ : Indep (MeasurableSpace.comap π₁ inferInstance)
      (MeasurableSpace.comap (fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦ p.1 k)
        inferInstance) Q :=
    (IndepFun_iff_Indep _ _ _).1 (os3_indepFun_prod hR hk (os3_indepFun_shells M k))
  have hind₂ : Indep (MeasurableSpace.comap π₂ inferInstance)
      (MeasurableSpace.comap (fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦ p.2.1)
        inferInstance) Q :=
    (IndepFun_iff_Indep _ _ _).1 os3_indepFun_copy.1
  have hlaw₁ : Q.map (fun p ↦ p.1 k) = ν := by
    change Q.map ((fun ω : ℤ → ShellField d ↦ ω k) ∘ Prod.fst) = ν
    rw [← Measure.map_map hk measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hlaw₂ : Q.map (fun p ↦ p.2.1) = ν := os3_indepFun_copy.2
  -- joint measurability of the two fields
  have hco : ∀ (a b : Fin d), Measurable fun p : Vec d × (ℤ → ShellField d) ↦
      (coeffField M.nu m p.2).toFun p.1 a b := fun a b ↦
    AnomalousScaling.LocalStability.measurable_coeffField_prod M.nu m a b fun x ↦
      measurable_apply_entry x a b |>.comp (measurable_coeffField M.nu m)
  have hfield : ∀ (G : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d))
      (F : (ℤ → ShellField d) × ShellField d × ShellField d → ℤ → ShellField d),
      Measurable[G] F → ∀ a b : Fin d, Measurable[MeasurableSpace.prod inferInstance G]
        fun p : Vec d × ((ℤ → ShellField d) × ShellField d × ShellField d) ↦
          (coeffField M.nu m (F p.2)).toFun p.1 a b := fun G F hF a b ↦ by
    have h2 : Measurable[MeasurableSpace.prod inferInstance G]
        fun p : Vec d × ((ℤ → ShellField d) × ShellField d × ShellField d) ↦ (p.1, F p.2) := by
      let := G
      exact measurable_fst.prodMk (hF.comp measurable_snd)
    have H := (hco a b).comp h2
    exact H
  have hF₁ : Measurable[MeasurableSpace.comap π₁ inferInstance]
      fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦ Function.update p.1 k p.2.1 := by
    let Φ := fun (y : ({i : ℤ // i ≠ k} → ShellField d) × ShellField d × ShellField d) (i : ℤ) ↦
      if hi : i = k then y.2.1 else y.1 ⟨i, hi⟩
    have hΦ : Measurable Φ := Measurable.of_eval fun i ↦ by
      by_cases hi : i = k
      · simp only [Φ, dite_eq_left hi]
        exact measurable_snd.fst
      · simp only [Φ, dite_eq_right hi]
        exact (measurable_pi_apply (⟨i, hi⟩ : {i : ℤ // i ≠ k})).comp measurable_fst
    have e : (fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦
        Function.update p.1 k p.2.1) = Φ ∘ π₁ := by
      funext p i
      by_cases hi : i = k
      · subst hi
        simp [Φ, π₁]
      · simp [Φ, π₁, R, hi]
    rw [e]
    exact hΦ.comp (comap_measurable π₁)
  have hF₂ : Measurable[MeasurableSpace.comap π₂ inferInstance]
      fun p : (ℤ → ShellField d) × ShellField d × ShellField d ↦ Function.update p.1 k p.2.2 :=
    (measurable_update' (a := k)).comp (comap_measurable π₂)
  have hη₁ : ∀ a b : Fin d, Measurable[MeasurableSpace.prod inferInstance
        (MeasurableSpace.comap π₁ inferInstance)]
      fun p : Vec d × ((ℤ → ShellField d) × ShellField d × ShellField d) ↦
        os3Eta M L m k p.2 1 p.1 a b := fun a b ↦ hfield _ _ hF₁ a b
  have hη₂ : ∀ a b : Fin d, Measurable[MeasurableSpace.prod inferInstance
        (MeasurableSpace.comap π₂ inferInstance)]
      fun p : Vec d × ((ℤ → ShellField d) × ShellField d × ShellField d) ↦
        os3Eta M L m k p.2 2 p.1 a b := fun a b ↦ hfield _ _ hF₂ a b
  -- measurability of the four norms
  have hfull : ∀ (b : Fin 4) (G : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d)),
      G ≤ mΩ → (∀ a a' : Fin d, Measurable[MeasurableSpace.prod inferInstance G]
        fun p : Vec d × ((ℤ → ShellField d) × ShellField d × ShellField d) ↦
          os3Eta M L m k p.2 b p.1 a a') → ∀ a a' : Fin d,
        @Measurable _ _ (MeasurableSpace.prod inferInstance mΩ) _
          fun p : Vec d × ((ℤ → ShellField d) × ShellField d × ShellField d) ↦
            os3Eta M L m k p.2 b p.1 a a' := fun b G hG hη a a' ↦
    (hη a a').mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono hG)) le_rfl
  have hsol : ∀ (b : Fin 4), (∀ a a' : Fin d,
        Measurable fun p : Vec d × ((ℤ → ShellField d) × ShellField d × ShellField d) ↦
          os3Eta M L m k p.2 b p.1 a a') →
      ∀ u : (ℤ → ShellField d) × ShellField d × ShellField d → H1Function (cube x₀ m),
        (∀ p, IsDivFormWeakSolutionOn (os3Eta M L m k p b) (cube x₀ m) (u p) 0 ∧
          ∃ z : H10Function (cube x₀ m), z.toH1Function.toFun =ᵐ[volume.restrict (cube x₀ m)]
            fun y ↦ (u p).toFun y - vecDot (basisVec e) y) →
      ∀ K : (ℤ → ShellField d) × ShellField d × ShellField d → ShellField d, Measurable K →
        Measurable fun p ↦ foNegForcing σ x₀ m (partitionForcing (K p) k x₀ m (u p).toFun) := by
    intro b hηm u hu K hK
    obtain ⟨Φ, hΦ, hae⟩ := oneShell_exists_measurable_solution hV hVd hηm
      (fun p ↦ os3Eta_elliptic M L m k p b hVd.2.1) (ξ := fun _ ↦ basisVec e) measurable_const u
      (fun p ↦ (hu p).1) (fun p ↦ (hu p).2)
    exact oneShell_measurable_negForcing le_rfl hK σ k subset_rfl u hΦ hae
  have hlin : ∀ K : (ℤ → ShellField d) × ShellField d × ShellField d → ShellField d,
      Measurable K → Measurable fun p ↦ foNegForcing σ x₀ m
        (partitionForcing (K p) k x₀ m fun y ↦ vecDot (basisVec e) y) := fun K hK ↦ by
    have hΦ : Measurable fun p : ((ℤ → ShellField d) × ShellField d × ShellField d) × Vec d ↦
        vecDot (basisVec e) p.2 := by
      simp only [vecDot]
      exact Finset.measurable_fun_sum _ fun a _ ↦
        ((measurable_pi_apply a).comp measurable_snd).const_mul _
    have H := oneShell_measurable_negForcing (G := inferInstance) le_rfl hK σ k
      (subset_rfl : cube x₀ m ⊆ cube x₀ m) (fun _ ↦ AnomalousScaling.TwoLevel.twoRemAffine x₀ m (basisVec e))
      hΦ (fun _ ↦ by rw [AnomalousScaling.TwoLevel.twoRemAffine_toFun])
    simpa only [AnomalousScaling.TwoLevel.twoRemAffine_toFun] using H
  let T : Fin 4 → (ℤ → ShellField d) × ShellField d × ShellField d → ℝ := ![
    fun p ↦ foNegForcing σ x₀ m (partitionForcing (p.1 k) k x₀ m (u₁ p).toFun),
    fun p ↦ foNegForcing σ x₀ m
      (partitionForcing (p.1 k) k x₀ m fun y ↦ vecDot (basisVec e) y),
    fun p ↦ foNegForcing σ x₀ m (partitionForcing p.2.1 k x₀ m (u₂ p).toFun),
    fun p ↦ foNegForcing σ x₀ m
      (partitionForcing p.2.1 k x₀ m fun y ↦ vecDot (basisVec e) y)]
  have hT : ∀ a, Measurable (T a) := fun a ↦ by
    fin_cases a
    exacts [hsol 1 (hfull 1 _ hπ₁.comap_le hη₁) u₁ hu₁ _ hK₁, hlin _ hK₁,
      hsol 2 (hfull 2 _ hπ₂.comap_le hη₂) u₂ hu₂ _ hK₂, hlin _ hK₂]
  have hq : E.indicator q = ∑ a, E.indicator (T a) := by
    have : q = ∑ a, T a := by
      funext p
      rw [Finset.sum_apply, Fin.sum_univ_four]
      rfl
    rw [this]
    exact Finset.indicator_sum _ _ _
  refine ⟨?_, ?_⟩
  · rw [hq]
    rw [Finset.sum_fn]
    exact Finset.measurable_fun_sum _ fun a _ ↦ (hT a).indicator hE
  intro B hB A
  set w : ℝ := √(1 + (((m - k).toNat : ℕ) : ℝ)) * (3 : ℝ) ^ (-(((m - k).toNat : ℕ) : ℝ) / 4)
    with hw
  have hw0 : 0 ≤ w := by positivity
  have hA : MeasurableSet A := hR hB
  set A₃ : Set ((ℤ → ShellField d) × ShellField d × ShellField d) := Prod.fst ⁻¹' A with hA₃
  have hQA : Q A₃ = P A := by
    rw [hA₃, show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (ShellField d × ShellField d)) from
      Set.prod_univ.symm, hQ, Measure.prod_prod, measure_univ, mul_one]
  have hQr : (P.restrict A).prod (ν.prod ν) = Q.restrict A₃ := by
    rw [hA₃, show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (ShellField d × ShellField d)) from
      Set.prod_univ.symm, hQ, ← Measure.prod_restrict, Measure.restrict_univ]
  have hA₁ : MeasurableSet[MeasurableSpace.comap π₁ inferInstance] A₃ :=
    ⟨Prod.fst ⁻¹' B, measurable_fst hB, rfl⟩
  have hA₂ : MeasurableSet[MeasurableSpace.comap π₂ inferInstance] A₃ :=
    ⟨Prod.fst ⁻¹' A, measurable_fst hA, rfl⟩
  have key : ∀ (a : Fin 4) (G : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d)),
      G ≤ mΩ → MeasurableSet[G] A₃ → ∀ b : ℝ,
      @foCondNorm _ mΩ G Q 16 (E.indicator fun p ↦ ENNReal.ofReal (T a p)) ≤ᵐ[Q]
        (fun _ ↦ ENNReal.ofReal b) →
      eLpNorm (E.indicator (T a)) 4 (Q.restrict A₃) ≤ ENNReal.ofReal b * P A ^ (1 / 4 : ℝ) := by
    intro a G hG hAG b hb
    have hm : Measurable[mΩ] (E.indicator fun p ↦ ENNReal.ofReal (T a p)) :=
      (hT a).ennreal_ofReal.indicator hE
    have h1 := os3_eLpNorm_restrict_le hG hm hb hAG
    rw [hQA] at h1
    refine le_of_eq_of_le (eLpNorm_congr_enorm_ae ((hT a).indicator hE).aestronglyMeasurable
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)) h1
    have h0 : 0 ≤ T a p := by fin_cases a <;> exact foNegForcing_nonneg (show 0 ≤ σ from (Annealed.sigmaBar M L').2.le) ..
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, enorm_eq_self,
        Real.enorm_of_nonneg h0]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, enorm_zero, enorm_zero]
  have hγs' : γ ≤ γs := hγ.trans (min_le_left _ _)
  have hγl' : γ ≤ γl := hγ.trans (min_le_right _ _)
  have h1 : ∀ a : Fin 4, eLpNorm (E.indicator (T a)) 4 (Q.restrict A₃) ≤
      ENNReal.ofReal ((![Cs, Cl, Cs, Cl] : Fin 4 → ℝ) a * √γ * w) * P A ^ (1 / 4 : ℝ) := by
    have hξ : vecNorm (basisVec e : Vec d) = 1 := by
      change ‖WithLp.toLp 2 (basisVec e)‖ = 1
      rw [show (basisVec e : Vec d) = Pi.single e 1 from funext fun a ↦ by
        simp [basisVec, Pi.single_apply], PiLp.toLp_single, PiLp.norm_single, norm_one]
    have hS : ∀ (b : Fin 4), b = 1 ∨ b = 2 → ∀ (G : MeasurableSpace
          ((ℤ → ShellField d) × ShellField d × ShellField d)), G ≤ mΩ →
        ∀ K : (ℤ → ShellField d) × ShellField d × ShellField d → ShellField d, Measurable[mΩ] K →
        Indep G (MeasurableSpace.comap K inferInstance) Q → @Measure.map _ _ mΩ _ K Q = ν →
        (∀ a a' : Fin d, Measurable[MeasurableSpace.prod inferInstance G]
          fun p : Vec d × ((ℤ → ShellField d) × ShellField d × ShellField d) ↦
            os3Eta M L m k p.2 b p.1 a a') →
        ∀ u : (ℤ → ShellField d) × ShellField d × ShellField d → H1Function (cube x₀ m),
        (∀ p, IsDivFormWeakSolutionOn (os3Eta M L m k p b) (cube x₀ m) (u p) 0 ∧
          ∃ z : H10Function (cube x₀ m), z.toH1Function.toFun =ᵐ[volume.restrict (cube x₀ m)]
            fun y ↦ (u p).toFun y - vecDot (basisVec e) y) →
        @foCondNorm _ mΩ G Q 16 (E.indicator fun p ↦ ENNReal.ofReal
          (foNegForcing σ x₀ m (partitionForcing (K p) k x₀ m (u p).toFun))) ≤ᵐ[Q]
          fun _ ↦ ENNReal.ofReal (Cs * √γ * w) := by
      intro b hb G hG K hK hind hlaw hη u hu
      have H := Hs (Ω := (ℤ → ShellField d) × ShellField d × ShellField d) (G := G) (μ := Q) hG M γ
        hM hγs' h hh L' m hmL' x₀ m hx₀ le_rfl k hL'k hkm hK hind hlaw M.nu M.nu_pos
        (fun p ↦ os3Eta M L m k p b) hη (fun p ↦ os3Eta_elliptic M L m k p b hVd.2.1)
        (fun p ↦ Filter.Eventually.of_forall fun x ↦ os3Eta_symmPart M L m k p b x)
        (fun _ ↦ basisVec e) measurable_const u (fun p ↦ (hu p).1) (fun p ↦ (hu p).2) E
        (fun p hp ↦ hgood p hp b hb) x₀ m (Or.inl ⟨rfl, rfl⟩)
      simpa only [hξ, mul_one, hw, ← mul_assoc] using H
    have hL : ∀ (G : MeasurableSpace ((ℤ → ShellField d) × ShellField d × ShellField d)),
        G ≤ mΩ →
        ∀ K : (ℤ → ShellField d) × ShellField d × ShellField d → ShellField d, Measurable[mΩ] K →
        Indep G (MeasurableSpace.comap K inferInstance) Q → @Measure.map _ _ mΩ _ K Q = ν →
        @foCondNorm _ mΩ G Q 16 (E.indicator fun p ↦ ENNReal.ofReal
          (foNegForcing σ x₀ m
            (partitionForcing (K p) k x₀ m fun y ↦ vecDot (basisVec e) y))) ≤ᵐ[Q]
          fun _ ↦ ENNReal.ofReal (Cl * √γ * w) := by
      intro G hG K hK hind hlaw
      have H := Hl (Ω := (ℤ → ShellField d) × ShellField d × ShellField d) (G := G) (μ := Q) hG M γ
        hM hγl' h hh L' k hkN hK hind hlaw x₀ m hkm x₀ m subset_rfl (fun _ ↦ basisVec e)
        measurable_const E
      simpa only [hξ, mul_one, hw, ← mul_assoc] using H
    intro a
    fin_cases a
    · exact key 0 _ hπ₁.comap_le hA₁ _
        (hS 1 (Or.inl rfl) _ hπ₁.comap_le _ hK₁ hind₁ hlaw₁ hη₁ u₁ hu₁)
    · exact key 1 _ hπ₁.comap_le hA₁ _ (hL _ hπ₁.comap_le _ hK₁ hind₁ hlaw₁)
    · exact key 2 _ hπ₂.comap_le hA₂ _
        (hS 2 (Or.inr rfl) _ hπ₂.comap_le _ hK₂ hind₂ hlaw₂ hη₂ u₂ hu₂)
    · exact key 3 _ hπ₂.comap_le hA₂ _ (hL _ hπ₂.comap_le _ hK₂ hind₂ hlaw₂)
  rw [hQr, hq]
  refine (eLpNorm_sum_le (by norm_num)).trans ((Finset.sum_le_sum fun a _ ↦ h1 a).trans_eq ?_)
  rw [← Finset.sum_mul, Fin.sum_univ_four]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [hw]
  ring

end AnomalousScaling.FirstOrder
