module

public import AnomalousScaling.FirstOrder.OneShell4.SampleBound
public import AnomalousScaling.FirstOrder.OneShell4.CopyNorm
public import AnomalousScaling.FirstOrder.OneShell12.Weights
import AnomalousScaling.FirstOrder.OneShell4.CopyCentred
import AnomalousScaling.FirstOrder.OneShell4.CentredAssembly
import AnomalousScaling.FirstOrder.OneShellA.Family
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.MatrixNorms

/-!
# The intermediate-shell estimate for Step 5

On the good event, the two-copy sample gives the centred term and
(e.fo.rem). Sum the coordinate estimates for the operator norm and
condition the centred part on the original lower shells.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Homogenization.Book.Ch02
open AnomalousScaling.TwoLevel (partitionForcing)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

private theorem band_operator_of_columns {d : ℕ} (A : Mat d) (q : Fin d → ℝ) (C R : ℝ)
    (hcol : ∀ e, vecNorm (matVecMul A (basisVec e)) ≤ C * q e + C * R) :
    matrixOperatorNorm A ≤ ((d : ℝ) * C) * (∑ e, q e) + ((d : ℝ) * C * d) * R := by
  refine (Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry A).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ ≤ ∑ e : Fin d, (d : ℝ) * (C * q e + C * R) := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      have h := Finset.sum_le_card_nsmul Finset.univ (fun r : Fin d ↦ |A r e|)
        (C * q e + C * R) (fun r _ ↦ ?_)
      · simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
      · have he : matVecMul A (basisVec e) r = A r e :=
          congrFun (Matrix.mulVec_single_one _ e) r
        rw [← he]
        exact (compare_abs_le_vecNorm _ r).trans (hcol e)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Step 4 of AZ Proposition p.oneshell(b), for (L'<kle L), with the
two copies integrated as in Step 5. -/
theorem fo_oneShell_band (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hc : 0 < cstar)
    (hκ : 2 / 3 < κ) (hκ1 : κ < 1) (j Nstar : ℕ) (hj : 2 ≤ j) (hN : j + 1 ≤ Nstar) {s : ℝ}
    (hs : 0 < s) (hsN : s * (128 * Nstar) ≤ 1) :
    ∃ C εbar γ₀ : ℝ, 0 < C ∧ 0 < εbar ∧ εbar ≤ 1 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ → ∀ (n L' L m : ℤ), m - L = h → L - L' = j * h →
      ∀ (hs' : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ), L' < k → k ≤ L →
      let Ω := (ℤ → ShellField d) × ShellField d × ShellField d
      let mΩ : MeasurableSpace Ω := inferInstance
      let x : Fin 3 × Fin 2 → Vec d := fun a ↦ (![latticePt n 0, latticePt n i.1.1] : Fin 2 → Vec d) a.2
      let mV : Fin 3 × Fin 2 → ℤ := fun a ↦ (![m, L] : Fin 2 → ℤ) a.2
      let η : Ω → Fin 3 × Fin 2 → CoeffField d :=
        fun p a ↦ coeffField M.nu (mV a) (fun l ↦ oneShellBandCopies k (a.1, l) p)
      let E := {p | IsFoGood s (sigmaBar M L') L' (εbar / (2 * j * h)) x mV (η p)}
      let ς := fun p ↦ foSigma s (sigmaBar M L') L' m x mV (η p)
      let ν := M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k
      let μ := M.P.toMeasure.prod (ν.prod ν)
      let G := MeasurableSpace.comap (fun (p : Ω) (l : Set.Iic L') ↦ p.1 l) inferInstance
      let X := oneShellBandFactor M i k
      MeasurableSet[mΩ] E ∧ Measurable[mΩ] ς ∧ Measurable[mΩ] X ∧
      @Indep Ω (@completion Ω mΩ μ G) (MeasurableSpace.comap X inferInstance) mΩ μ ∧
      ∃ c : Ω → ℝ≥0∞, Measurable[mΩ] c ∧
        (∀ᵐ ω ∂M.P.toMeasure, ∀ j' j'' : ShellField d, (ω, j', j'') ∈ E →
          ENNReal.ofReal (matrixOperatorNorm
              (coarseSlope M hs' i ω - resampledSlope M hs' i k ω j')) ≤
            c (ω, j', j'') + ENNReal.ofReal (C * γ ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 4 *
              X (ω, j', j'') * (1 + γ ^ (-(1 / 128) : ℝ) * ς (ω, j', j'')) ^ 2 *
              (ς (ω, j', j'') + √γ))) ∧
        (@foCondNorm _ (Root.completedSigma M) (sigmaLE M L' Set.univ) (Root.completedLaw M) 4
            (fun ω ↦ (∫⁻ y, ∫⁻ z, c (ω, y, z) ^ (4 : ℝ) ∂ν ∂ν) ^ (1 / 4 : ℝ))
          ≤ᵐ[Root.completedLaw M]
            fun _ ↦ ENNReal.ofReal (C * √γ * oneShellWeight γ L m k)) ∧
        eLpNorm X 8 μ ≤ ENNReal.ofReal (C * (h : ℝ) ^ 2) := by
  obtain ⟨Cp, εp, γp, hCp, hεp, hεp1, hγp, -, HP⟩ :=
    oneShell_band_sample_le d hd hc hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Cc, εc, γc, hCc, hεc, hεc1, hγc, HC⟩ :=
    oneShell_band_centred_cube d hd hc hκ hκ1 j Nstar hj hN hs hsN
  obtain ⟨Cm, γm, hCm, hγm, HM⟩ := oneShell_band_upper_moments d Nstar hc
  obtain ⟨Ca, hCa, HA⟩ := oneShell_band_centred_assembly
  obtain ⟨Ci, γi, hCi, hγi, HI⟩ := fo_input d hc hκ hκ1 Nstar
  let ε := min εp εc
  let γ₀ := min (1 / 729) (min γp (min γc (min γm γi)))
  let C₁ := (d : ℝ) * Cp
  let C₂ := C₁ * (Ca * d * (Cc * (1 + Cm)))
  let C₃ := C₁ * d
  let C := C₂ + C₃ + Cm
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  refine ⟨C, ε, γ₀, by dsimp only [C]; positivity, lt_min hεp hεc,
    (min_le_left _ _).trans hεp1, lt_min (by norm_num) (lt_min hγp (lt_min hγc (lt_min hγm hγi))),
    (min_le_left _ _).trans (by norm_num), ?_⟩
  intro M γ hM hγ h hh n L' L m hmL hLL hs' i k hk' hk Ω mΩ x mV η E ς ν μ G X
  obtain rfl : M.gamma = γ := hM.1
  let : MeasurableSpace Ω := mΩ
  have hγ₀ := M.shellPrefix.gamma_pos
  have hγ729 := hγ.trans (min_le_left _ _)
  have hγp' := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγc' := hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγm' := hγ.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hγi' := hγ.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hlog : Real.logb 3 M.gamma ≤ -6 := by
    refine (Real.logb_le_iff_le_rpow (by norm_num) hγ₀).2 ?_
    have e : (3 : ℝ) ^ (-6 : ℝ) = 1 / 729 := by rw [Real.rpow_neg zero_le_three]; norm_num
    exact e ▸ hγ729
  have hh3 : (3 : ℕ) ≤ h := by
    have H : (3 : ℤ) ≤ ⌈κ * |Real.logb 3 M.gamma|⌉ := by
      have hreal : (3 : ℝ) ≤ κ * |Real.logb 3 M.gamma| := by
        rw [abs_of_nonpos (by linarith only [hlog])]
        nlinarith only [mul_le_mul_of_nonneg_left (show 6 ≤ -Real.logb 3 M.gamma by linarith only [hlog])
          (show 0 ≤ κ by linarith only [hκ]), hκ]
      exact_mod_cast hreal.trans (Int.le_ceil _)
    have H' : (3 : ℤ) ≤ (h : ℤ) := by
      rw [hh]
      exact H
    exact_mod_cast H' 
  have hh1 : 1 ≤ h := by omega
  have hLL6 : L' ≤ L - 6 := by
    have hj' : (2 : ℤ) ≤ j := by exact_mod_cast hj
    have hh' : (3 : ℤ) ≤ h := by exact_mod_cast hh3
    have H : (2 : ℤ) * 3 ≤ (j : ℤ) * h := mul_le_mul hj' hh' (by norm_num) (Int.natCast_nonneg _)
    norm_num at H
    omega
  have hLm2 : L + 2 ≤ m := by omega
  have hm : m - L' = (j + 1) * h := by
    rw [show m - L' = (m - L) + (L - L') by ring, hmL, hLL]
    ring
  have hN' : ((j : ℤ) + 1) * h ≤ Nstar * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Int.natCast_nonneg _)
  have hgh := (HI M hM.2.1 hγi' h hh L' L' (by simp; positivity)).2.2.1
  have hsmall : M.gamma * h ≤ 1 := hgh.trans (Real.sqrt_le_one.2 (hγ729.trans (by norm_num)))
  obtain ⟨hXm, hXi, hXn, hξn⟩ := HM M hM hγm' hs' i k h hh1 (hm.trans_le hN') hmL hsmall
  have hmk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmk.aemeasurable).2 inferInstance
  have hG : G ≤ mΩ := ((Measurable.of_eval (fun l : Set.Iic L' ↦
    (measurable_pi_apply l.1).comp (measurable_fst : Measurable[mΩ] (Prod.fst : Ω → ℤ → ShellField d)))) :
    Measurable[mΩ] fun (p : Ω) (l : Set.Iic L') ↦ p.1 l).comap_le
  have hXI : Indep (completion μ G) (MeasurableSpace.comap X inferInstance) μ :=
    indep_of_indep_of_le (indep_completion hXi) le_rfl le_sup_left
  let xp := latticePt n (0 : Fin d → ℤ)
  let xv := latticePt n i.1.1
  let y := latticePt n i.1.2
  let σ := sigmaBar M L'
  have hσ := (Annealed.sigmaBar M L').2
  have hηerr (a : Fin 3 × Fin 2) (z : Vec d) (l : ℤ) :
      Measurable[mΩ] fun p ↦ foError (s / 8) σ z l (η p a) := by
    obtain ⟨a, b⟩ := a
    fin_cases a
    · exact os3_measurable_foError M L (mV (0, b)) k (by positivity) hσ 0 z l
    · exact os3_measurable_foError M L (mV (1, b)) k (by positivity) hσ 1 z l
    · exact os3_measurable_foError M L (mV (2, b)) k (by positivity) hσ 2 z l
  have hE : MeasurableSet[mΩ] E := measurableSet_isFoGood hηerr _
  have hς : Measurable[mΩ] ς := measurable_foSigma hηerr m
  refine ⟨hE, hς, hXm, hXI, ?_⟩
  let ζ (e : Fin d) (ω : ℤ → ShellField d) := matVecMul (1 + osaT M i m ω) (basisVec e)
  let P := M.P.toMeasure
  have hζ (e : Fin d) : Measurable[MeasurableSpace.comap
      (fun (ω : ℤ → ShellField d) (l : Set.Ioi L) ↦ ω l) inferInstance] (ζ e) := by
    have hT := oneShell_band_measurable_osaT M hs' i id
      (G := MeasurableSpace.comap (fun (ω : ℤ → ShellField d) (l : Set.Ioi L) ↦ ω l) inferInstance)
      (fun l hl ↦ by
        let F := fun (ω : ℤ → ShellField d) (r : Set.Ioi L) ↦ ω r
        change Measurable[MeasurableSpace.comap F inferInstance]
          ((fun w : Set.Ioi L → ShellField d ↦ w ⟨l, (Finset.mem_Ioc.1 hl).1⟩) ∘ F)
        exact (measurable_pi_apply _).comp (comap_measurable F))
    have hcont : Continuous fun A : Mat d ↦ matVecMul (1 + A) (basisVec e) := by
      change Continuous fun A : Mat d ↦ (1 + A).mulVec (basisVec e)
      fun_prop
    exact hcont.measurable.comp hT
  have hη (a : Fin 3 × Fin 2) (p : Ω) : IsUniformlyElliptic (cube (x a) (mV a)) (η p a) :=
    coeffField_isUniformlyElliptic M.nu_pos _ _ (cube_isDomain _ _).2.1
  have heU (a : Fin 3) (e : Fin d) (p : Ω) :=
    osa_exists_solution (compare_cube_domain xp m).1 (cube_isDomain xp m)
      (hη (a, 0) p) (basisVec e)
  have heV (a : Fin 3) (e : Fin d) (p : Ω) :=
    osa_exists_solution (compare_cube_domain xv L).1 (cube_isDomain xv L)
      (hη (a, 1) p) (ζ e p.1)
  choose u hu using heU
  choose v hv using heV
  let qP (e : Fin d) (z : Vec d) (t : ℤ) (p : Ω) :=
    foNegForcing σ z t (partitionForcing (p.1 k) k xp m (u 1 e p).toFun) +
    foNegForcing σ z t (partitionForcing p.2.1 k xp m (u 2 e p).toFun)
  let qV (e : Fin d) (p : Ω) :=
    foNegForcing σ xv L (partitionForcing (p.1 k) k xv L (v 1 e p).toFun) +
    foNegForcing σ xv L (partitionForcing p.2.1 k xv L (v 2 e p).toFun)
  let pU (e : Fin d) (z : Vec d) (t : ℤ) := E.indicator fun p ↦ ENNReal.ofReal (qP e z t p)
  let pV (e : Fin d) := E.indicator fun p ↦ ENNReal.ofReal (qV e p)
  have good p (hp : p ∈ E) (b : Fin 2) (a : Fin 3) :
      IsFoGood s σ L' (εc / (2 * j * h))
        (fun _ : Unit ↦ x (a, b)) (fun _ ↦ mV (a, b)) (fun _ ↦ η p (a, b)) :=
    fun _ z l hz ↦ (hp (a, b) z l hz).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
  have hgoodU p (hp : p ∈ E) (a : Fin 4) (ha : a = 1 ∨ a = 2) :
      IsFoGood s σ L' (εc / (2 * j * h)) (fun _ : Unit ↦ xp) (fun _ ↦ m)
        (fun _ ↦ os3Eta M L m k p a) := by
    rcases ha with rfl | rfl
    · exact good p hp 0 1
    · exact good p hp 0 2
  have hgoodV p (hp : p ∈ E) (a : Fin 4) (ha : a = 1 ∨ a = 2) :
      IsFoGood s σ L' (εc / (2 * j * h)) (fun _ : Unit ↦ xv) (fun _ ↦ L)
        (fun _ ↦ os3Eta M L L k p a) := by
    rcases ha with rfl | rfl
    · exact good p hp 1 1
    · exact good p hp 1 2
  obtain ⟨hlat, _, _, _⟩ := osa_geometry hs' i
  have hcU e := HC M M.gamma hM hγc' h hh L' L m hm xp m (hlat 0) le_rfl k hk' hk
    (hk.trans hs'.2.2) (fun _ ↦ basisVec e) measurable_const (u 1 e) (u 2 e)
    (hu 1 e) (hu 2 e) E hE hgoodU
  have hcV e := HC M M.gamma hM hγc' h hh L' L m hm xv L (hlat 1) hs'.2.2 k hk' hk hk
    (ζ e) (hζ e) (v 1 e) (v 2 e) (hv 1 e) (hv 2 e) E hE hgoodV xv L (Or.inl ⟨rfl, rfl⟩)
  have hvBasis (e : Fin d) : eLpNorm (fun _ : ℤ → ShellField d ↦ vecNorm (basisVec e)) 16 P ≤ 1 := by
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _)]
    simp only [measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm,
      Real.norm_of_nonneg (vecNorm_nonneg _)]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz.vecNorm_basisVec_le_one e)
  let A := Cc * (1 + Cm) * √M.gamma
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let b (t : ℤ) := ENNReal.ofReal
    (A * √(1 + ((t - k).toNat : ℝ)) * (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4))
  have bnd t {r : ℝ≥0∞} (hr : r ≤ ENNReal.ofReal (1 + Cm)) :
      ENNReal.ofReal (Cc * √M.gamma * √(1 + ((t - k).toNat : ℝ)) *
        (3 : ℝ) ^ (-((t - k).toNat : ℝ) / 4)) * r ≤ b t := by
    refine (mul_le_mul' le_rfl hr).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [A]
    ring
  have h1Cm : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + Cm) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hCm.le)
  have hUpper t (ht : t ∈ Finset.Ioc (L - 6) (m - 2)) : IsFoInner 1 L' xp m y t :=
    (osa_isFoInner hs' (by omega) hLm2 i).1 t
      (by have := (Finset.mem_Ioc.1 ht).1; omega) (Finset.mem_Ioc.1 ht).2
  have hu₀ e := hcU e xp m (Or.inl ⟨rfl, rfl⟩)
  have hu₁ e t ht := hcU e y t (Or.inr (hUpper t ht))
  obtain ⟨hq, hqcond⟩ := HA hG M.gamma A hA L m k hk hs'.2.2 d
    (fun e ↦ pU e xp m) pV (fun e t ↦ pU e y t)
    (fun e ↦ (hu₀ e).1) (fun e ↦ (hcV e).1) (fun e t ht ↦ (hu₁ e t ht).1)
    (fun e ↦ (hu₀ e).2.mono fun _ h ↦ h.trans (bnd m ((hvBasis e).trans h1Cm)))
    (fun e ↦ (hcV e).2.mono fun _ h ↦ h.trans
      (bnd L ((hξn e).trans (ENNReal.ofReal_le_ofReal (by linarith)))))
    (fun e t ht ↦ (hu₁ e t ht).2.mono fun _ h ↦ h.trans (bnd t ((hvBasis e).trans h1Cm)))
  let q (p : Ω) := ∑ e, (pU e xp m p + pV e p + ∑ t ∈ Finset.Ioc (L - 6) (m - 2), pU e y t p)
  let c (p : Ω) := ENNReal.ofReal C₁ * q p
  have hcm : Measurable[mΩ] c := measurable_const.mul hq
  have hC₃C : C₃ ≤ C := by dsimp only [C]; linarith only [hC₂, hCm]
  have hC₂C : C₂ ≤ C := by dsimp only [C]; linarith only [hC₃, hCm]
  refine ⟨c, hcm, ?_, ?_, hXn.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hC₂, hC₃]) (sq_nonneg _)))⟩
  · filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω j' j'' hp
    let p : Ω := (ω, j', j'')
    let S := ς p
    let R := M.gamma ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 4 * X p *
      (1 + M.gamma ^ (-(1 / 128) : ℝ) * S) ^ 2 * (S + √M.gamma)
    have hS : 0 ≤ S := foSigma_nonneg hs ..
    have hX : 0 ≤ X p := by
      dsimp only [X, oneShellBandFactor]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg
          (add_nonneg zero_le_one (vecNorm_nonneg _)) _))
        (add_nonneg zero_le_one (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg M.gamma))
          (matrixOperatorNorm_nonneg _)))
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    have hg : IsFoGood s σ L' (εp / (2 * j * h)) x mV (η p) :=
      fun a z t hz ↦ (hp a z t hz).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    have H e := HP M hM hγp' h hh1 hh n L' L m hm hLL6 hLm2 hs' i k hk' hk p hω hg
      e (fun a ↦ u a e p) (fun a ↦ v a e p) (fun a ↦ hu a e p) (fun a ↦ hv a e p)
    let A₀ := coarseSlope M hs' i ω - resampledSlope M hs' i k ω j'
    let Q e := qP e xp m p + qV e p + ∑ t ∈ Finset.Ioc (L - 6) (m - 2), qP e y t p
    have hQP e z t : 0 ≤ qP e z t p :=
      add_nonneg (foNegForcing_nonneg hσ.le ..) (foNegForcing_nonneg hσ.le ..)
    have hQV e : 0 ≤ qV e p :=
      add_nonneg (foNegForcing_nonneg hσ.le ..) (foNegForcing_nonneg hσ.le ..)
    have hQ e : 0 ≤ Q e := add_nonneg (add_nonneg (hQP e xp m) (hQV e))
      (Finset.sum_nonneg fun t _ ↦ hQP e y t)
    have hqe : q p = ENNReal.ofReal (∑ e, Q e) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ hQ e)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [pU, pV, Q]
      simp only [Set.indicator_of_mem (show p ∈ E from hp)]
      rw [ENNReal.ofReal_add (add_nonneg (hQP e xp m) (hQV e))
        (Finset.sum_nonneg fun t _ ↦ hQP e y t), ENNReal.ofReal_add (hQP e xp m) (hQV e),
        ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hQP e y t)]
    have hcol e : vecNorm (matVecMul A₀ (basisVec e)) ≤ Cp * Q e + Cp * R := by
      have hc := H e
      change _ ≤ Cp * (qP e xp m p + (∑ t ∈ Finset.Ioc (L - 6) (m - 2), qP e y t p) + qV e p) +
        Cp * M.gamma ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 4 * X p *
          (1 + M.gamma ^ (-(1 / 128) : ℝ) * S) ^ 2 * (S + √M.gamma) at hc
      dsimp only [Q, R]
      linarith only [hc]
    have hbnd : matrixOperatorNorm A₀ ≤ C₁ * (∑ e, Q e) + C₃ * R :=
      band_operator_of_columns A₀ Q Cp R hcol
    refine (ENNReal.ofReal_le_ofReal hbnd).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg hC₁ (Finset.sum_nonneg fun e _ ↦ hQ e)) (mul_nonneg hC₃ hR),
      ENNReal.ofReal_mul hC₁, ← hqe]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_mul_of_nonneg_right hC₃C hR).trans_eq (by dsimp only [R]; ring)
  · refine oneShell_band_condNorm_of_prod M L' k hcm ?_
    have hmul := oneShell_band_foCondNorm_mul (G := G) (μ := μ) (q := 16)
      (by norm_num) (a := ENNReal.ofReal C₁) ENNReal.ofReal_ne_top q
    filter_upwards [hmul, hqcond] with p ha hq
    rw [ha]
    refine (mul_le_mul' le_rfl hq).trans ?_
    have hW : 0 ≤ oneShellWeight M.gamma L m k := by
      rw [oneShellWeight, ite_eq_left hk]
      positivity
    rw [← ENNReal.ofReal_mul hC₁]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = C₂ * √M.gamma * oneShellWeight M.gamma L m k := by dsimp only [C₂, A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂C (Real.sqrt_nonneg _)) hW

end AnomalousScaling.FirstOrder
