module

public import AnomalousScaling.Prelim.RegAB.Triple
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.TwoLevel.A2.SkewDrift
import AnomalousScaling.Prelim.RegC.Representative
import Algsuperdiff.Section5.Support.VecGauge

/-!
# Localized drift with the root's regularity constants

The drift estimates of AZ 09:446–455 and 09:474–478 use the same
localized regularity constants as the root count.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open DivergenceFormProcess.Decay
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Prelim
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

theorem twoLevel_sizeDelta_congr_ae (σ : ℤ → ℝ) (l : ℤ) {W : Set (Vec d)}
    {u v : Vec d → Vec d} (h : u =ᵐ[volume.restrict W] v) :
    sizeDelta σ l W u = sizeDelta σ l W v := by
  unfold sizeDelta holderHalfSeminorm
  congr 1
  refine iInf_congr fun f ↦ ?_
  rw [show (f =ᵐ[volume.restrict W] u) = (f =ᵐ[volume.restrict W] v) from
    propext ⟨fun ha ↦ ha.trans h, fun ha ↦ ha.trans h.symm⟩]

private theorem twoLevel_nbhd_contains_ball [NeZero d] (V : Window d) :
    {x : Vec d | ‖x - V.centre‖ < 2 / 3 * (3 : ℝ) ^ V.scale} ⊆
      matVecMul (V.rot : Mat d) ⁻¹' V.nbhd (rhoC d) := by
  intro x hx
  refine ⟨matVecMul (V.rot : Mat d) V.centre, V.centre_mem_carrier, ?_⟩
  rw [← show matVecMul (V.rot : Mat d) (x - V.centre) =
    matVecMul (V.rot : Mat d) x - matVecMul (V.rot : Mat d) V.centre from Matrix.mulVec_sub _ _ _,
    vecNorm_matVecMul_orthogonal V.rot.2]
  have hc : (2 / 3 : ℝ) ≤ rhoC d := by
    unfold rhoC rho2
    have H : (0 : ℝ) ≤ 3 ^ cG d := by positivity
    linarith only [H]
  have hdpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_neZero d)
  exact (vecNorm_le_sqrt_dim_mul_norm _).trans_lt
    ((mul_lt_mul_of_pos_left hx hdpos).trans_le (by
      rw [← mul_assoc, mul_comm (Real.sqrt d)]
      gcongr))

/-- The drift size on each subcube is controlled by the normalized size on
the enclosing cube and the rate-one count factor of the given root. -/
theorem exists_twoLevel_localized_drift (d : ℕ) [NeZero d] {cstar ε₀ δcnt CX : ℝ}
    (hcstar : 0 < cstar) (hCX : 1 ≤ CX) (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ H C : ℝ, 8 ≤ H ∧ 1 ≤ C ∧
      ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {h : ℕ}, H ≤ (h : ℝ) → ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ (V : Window d) (m : ℤ), V.scale ≤ m → ∀ (ω : ℤ → ShellField d),
      let U := rotCube (V.rot : Mat d) V.centre (V.scale + 1)
      let σ := sigmaBar M
      ∀ (u : H1Function U) (g : Vec d → Vec d), MemVectorL2 U g →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) U u g →
      ∀ {Cδ : ℝ}, 1 ≤ Cδ →
      ∀ (q : Vec d → Mat d), IsSkewW2Infty V.carrier q →
      ∀ {Z : ℝ}, 0 < Z → skewSize 1 V.scale V.carrier q ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * V.scale) * Z) →
      ∀ (S : Mat d), S ∈ Matrix.orthogonalGroup (Fin d) ℝ → ∀ (x : Vec d) (k : ℤ),
      k ≤ V.scale → rotCube S x k ⊆ V.carrier →
      sizeDelta σ k (rotCube S x k) (fun y ↦
        (u y - volumeAverage V.carrier u) • skewFieldDiv q y) ≤
        ENNReal.ofReal (C * Real.sqrt γ * Z) *
          (rootCountExp M.nu σ CX δcnt ε₀ h T V m ω *
            normalizedSize σ Cδ (V.scale + 1) U u.toFun g) *
          ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((V.scale : ℝ) - k)))) := by
  obtain ⟨γ₁, hγ₁, t₀, H, Cr, _, hH, hCr, hreg⟩ := hTriple
  obtain ⟨γ₂, hγ₂, Cd, hCd, hforce⟩ := exists_twoLevel_skew_drift d hcstar
  let C := Cd * Cr * Real.exp CX
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCd hCr) (Real.one_le_exp (zero_le_one.trans hCX))
  refine ⟨min γ₁ γ₂, ⟨lt_min hγ₁.1 hγ₂.1, (min_le_left ..).trans hγ₁.2⟩,
    H, C, hH, hC, ?_⟩
  intro γ M hM hγ h hh T hT V m hVm ω U σ u g hg hu Cδ hCδ q hq Z hZ hsize S hS x k hk hsub
  have hγpos : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  let X := windowCount M.nu σ δcnt ε₀ h T V m ω
  let N := normalizedSize σ Cδ (V.scale + 1) U u.toFun g
  let F := rootCountExp M.nu σ CX δcnt ε₀ h T V m ω
  let Mloc := (if X = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) * N
  have hExp : Mloc = ENNReal.ofReal (Real.exp CX) * (F * N) := by
    dsimp only [Mloc, F, rootCountExp, countExponential]
    change (if X = ⊤ then ⊤ else _) * N =
      ENNReal.ofReal (Real.exp CX) * ((if X = ⊤ then ⊤ else _) * N)
    rw [← mul_assoc]
    congr 1
    split_ifs
    · exact (ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne').symm
    · rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
  by_cases hfin : Mloc ≠ ⊤
  swap
  · have hFN : F * N = ⊤ := by
      by_contra ht
      exact hfin (hExp.trans_ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht))
    change _ ≤ _ * (F * N) * _
    rw [hFN, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by
      exact mul_pos (mul_pos (zero_lt_one.trans_le hC) (Real.sqrt_pos.2 hγpos)) hZ)).ne',
      ENNReal.top_mul (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos three_pos _)).ne']
    exact le_top
  have hgap (s : ℤ) (hs : s ∈ T) (t : ℤ) (ht : t ∈ T) (hst : s < t) :
      (h : ℝ) ≤ (t : ℝ) - s := by
    have H' := hT s hs t ht hst.ne
    rw [abs_of_neg (sub_neg.2 hst), neg_sub] at H'
    exact_mod_cast H'
  have heq : regularityThreshold T V.scale h ε₀ = countThreshold ε₀ h T V.scale := by
    funext l
    unfold regularityThreshold countThreshold
    have hfilter :
        T.filter (fun t : ℤ ↦ (l : ℝ) + (h : ℝ) ≤ t ∧ t ≤ V.scale) =
          T.filter (fun t : ℤ ↦ l + (h : ℤ) ≤ t ∧ t ≤ V.scale) := by
      refine Finset.filter_congr fun t _ ↦ and_congr_left' ?_
      constructor <;> intro H' <;> exact_mod_cast H'
    rw [hfilter]
    simp only [Int.cast_sub, neg_div]
  have hzero : IsSkewW2Infty U (0 : Vec d → Mat d) := by
    refine ⟨?_, fun _ _ ↦ differentiableAt_const _, 0, ?_⟩
    · intro y _
      ext i j
      change (0 : ℝ) = -0
      rw [neg_zero]
    · change LipschitzOnWith 0 (fderiv ℝ (fun _ : Vec d ↦ (0 : Mat d))) U
      rw [show fderiv ℝ (fun _ : Vec d ↦ (0 : Mat d)) = fun _ ↦ 0 from
        funext (fun _ ↦ fderiv_const_apply (0 : Mat d))]
      exact (LipschitzWith.const _).lipschitzOnWith
  have hu' : IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu m ω y + (0 : Mat d)) U u g := by
    simpa only [add_zero] using hu
  have hloc := (hreg γ M hM (hγ.trans (min_le_left ..)) h hh T hgap hVm V.rot V.rot.2
    V.centre _ (twoLevel_nbhd_contains_ball V) ω 0 hzero (.inl rfl) g hg u hu' Cδ hCδ).2
  have hσ : (fun k ↦ (Annealed.sigmaBar M k : ℝ)) = σ := rfl
  rw [hσ, heq] at hloc
  obtain ⟨v, hcont, hae, hholder, hbounded⟩ := hloc hfin
  obtain ⟨hcont', hae', hholder', hbounded'⟩ := regularity_representative_on_topCube
    V.rot.2 V.centre V.scale u.toFun v (Cr * Mloc.toReal) hcont hae hholder hbounded
  have hF := hforce M hM (hγ.trans (min_le_right ..)) V.rot V.rot.2 V.centre V.scale
    v hcont' q hq (A := Cr * Mloc.toReal) (mul_nonneg (zero_le_one.trans hCr) ENNReal.toReal_nonneg)
    hZ.le hholder' hbounded' hsize S hS x k hk hsub
  change v =ᵐ[volume.restrict V.carrier] u.toFun at hae'
  have havg : volumeAverage V.carrier v = volumeAverage V.carrier u := by
    rw [volumeAverage, volumeAverage, integral_congr_ae hae']
  have hge : (fun y ↦ (v y - volumeAverage V.carrier v) • skewFieldDiv q y)
      =ᵐ[volume.restrict (rotCube S x k)]
        (fun y ↦ (u y - volumeAverage V.carrier u) • skewFieldDiv q y) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae'] with y hy
    rw [havg, hy]
  rw [← twoLevel_sizeDelta_congr_ae σ k hge]
  refine hF.trans_eq ?_
  change _ = _ * (F * N) * _
  rw [show F * N = ENNReal.ofReal Mloc.toReal / ENNReal.ofReal (Real.exp CX) from by
    rw [ENNReal.ofReal_toReal hfin, hExp, mul_comm (ENNReal.ofReal (Real.exp CX)),
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]]
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [C]
  field_simp [Real.exp_ne_zero]

end AnomalousScaling.TwoLevel
