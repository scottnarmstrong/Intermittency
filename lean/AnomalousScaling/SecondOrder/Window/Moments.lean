module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Interfaces.WeightedMoments
import AnomalousScaling.Weighted.Moments.Bounds
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Weighted.Defs.Continuity
import AnomalousScaling.Root.Algebra.Calculus
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Cells

/-!
# Moments of remainders observed in a window

AZ Lemma l.so.window, from the weighted moments (b) in the range `𝓡₁` of *The multifractal
structure* (`p ≥ 1`); the order-two statement `window_moments_of_if` is derived from it. Cell
indices are relative to the window centre, as for the window cell moment.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ} [NeZero d]

private theorem window_norm_rpow_le (v : Vec d) {p : ℝ} (hp : 0 ≤ p) :
    vecNorm v ^ p ≤ (d : ℝ) ^ (p / 2) * ∑ i, |v i| ^ p := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |v i|)
  have hmax (j : Fin d) : |v j| ≤ |v i| :=
    hi ▸ Finset.le_sup' (f := fun i ↦ |v i|) (Finset.mem_univ j)
  have hs : vecNorm v ≤ Real.sqrt d * |v i| := by
    refine (sq_le_sq₀ (vecNorm_nonneg _) (by positivity)).1 ?_
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ = ∑ j : Fin d, |v j| ^ 2 := by simp only [sq_abs, ← pow_two]
      _ ≤ ∑ _j : Fin d, |v i| ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hmax j) 2
      _ = _ := by simp
  calc
    _ ≤ (Real.sqrt d * |v i|) ^ p := Real.rpow_le_rpow (vecNorm_nonneg _) hs hp
    _ = (d : ℝ) ^ (p / 2) * |v i| ^ p := by
      rw [Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * p = p / 2 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (v j)) _) (Finset.mem_univ i))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem window_normalization_le_one {e' : Vec d} (he' : vecNorm e' = 1) {p : ℝ}
    (hp : 0 ≤ p) : normalization e' p ≤ 1 := by
  have := isProbabilityMeasure_haarO (d := d)
  have hf : vecNorm (firstCoordVec d) = 1 := by
    have h : firstCoordVec d = Pi.single (0 : Fin d) 1 := by
      funext i
      simp only [firstCoordVec, Pi.single_apply, Fin.ext_iff, Fin.val_zero]
    rw [vecNorm, h, PiLp.toLp_single, PiLp.norm_single, norm_one]
  rw [normalization, he', Real.one_rpow, mul_one, kappa]
  have h := integral_mono_of_nonneg (μ := haarO d)
    (f := fun R : Matrix.orthogonalGroup (Fin d) ℝ ↦
      |vecDot (matVecMul R.1 (firstCoordVec d)) (firstCoordVec d)| ^ p)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (integrable_const (1 : ℝ))
  rw [integral_const, probReal_univ, one_smul] at h
  apply h
  refine ae_of_all _ fun R ↦ ?_
  rw [← Real.one_rpow p]
  exact Real.rpow_le_rpow (abs_nonneg _)
    ((abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans_eq (by
      rw [vecNorm_matVecMul_orthogonal R.2, hf, mul_one])) hp

/-- The order-`p` moment of the observed cell vectors is bounded pointwise by
the normalized size to the power `p` times the maximal observable. -/
theorem window_cell_bound {σ : ℤ → ℝ} {Cδ : ℝ} {n : ℤ} {V : Window d}
    (hn : n + 2 ≤ V.scale) (hrot : (V.rot : Mat d) = 1) {a : CoeffField d}
    (ha : IsUniformlyElliptic V.carrier a) {p : ℝ} (hp : 1 ≤ p) {e' : Vec d} (he' : vecNorm e' = 1)
    {Y : ℝ≥0∞} (u : Vec d → H1Function V.carrier) (g : Vec d → Vec d → Vec d)
    (hu : ∀ ξ, IsAdmissiblePair V a (u ξ) (g ξ))
    (hsize : ∀ ξ, normalizedSize σ Cδ V.scale V.carrier (u ξ).toFun (g ξ) ≤
      Y * ENNReal.ofReal (vecNorm ξ))
    (v : (Fin d → ℤ) → Vec d)
    (hv : ∀ z ∈ cellIndex d n (V.scale - 2), ∀ ξ,
      vecDot (v z) ξ = vecDot e' (volumeAverageVec
        (cube (V.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) (u ξ).grad)) :
    ENNReal.ofReal ((∑ᶠ z ∈ cellIndex d n (V.scale - 2), vecNorm (v z) ^ p) /
      (cellIndex d n (V.scale - 2)).ncard) ≤
      (d : ℝ≥0∞) ^ (2 * p) * (Y ^ p * maximalObservable σ Cδ n e' p V a) := by
  classical
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hf := finite_cellIndex_window (d := d) (show n ≤ V.scale - 2 by omega)
  let N := ((cellIndex d n (V.scale - 2)).ncard : ℝ)
  let S := maximalObservable σ Cδ n e' p V a
  let b (i : Fin d) : Vec d := Pi.single i 1
  have hcoord (i : Fin d) :
      ENNReal.ofReal ((∑ z ∈ hf.toFinset, |v z i| ^ p) / N) ≤ Y ^ p * S := by
    have hb : vecNorm (b i) = 1 := by
      have h := PiLp.norm_single (p := 2) (β := fun _ : Fin d ↦ ℝ) i (1 : ℝ)
      rwa [norm_one] at h
    have he0 : e' ≠ 0 := by
      intro h
      rw [h, show vecNorm (0 : Vec d) = 0 from norm_zero] at he'
      exact zero_ne_one he'
    have hN := hsize (b i)
    rw [hb, ENNReal.ofReal_one, mul_one] at hN
    have h := ofReal_windowCellMoment_le_maximalObservable σ Cδ he0
      (show 0 < p by linarith only [hp]) hn ha (hu (b i))
    refine le_trans ?_ (h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hN hp0) S))
    rw [windowCellMoment, finsum_mem_eq_finite_toFinset_sum _ hf]
    simp only [hrot, compare_rotCube_one,
      show matVecMul (1 : Mat d) e' = e' from Matrix.one_mulVec _]
    refine le_of_eq (congrArg (fun s : ℝ ↦ ENNReal.ofReal (s / N)) ?_)
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [← hv z (hf.mem_toFinset.1 hz) (b i), vecDot_single_right]
  rw [finsum_mem_eq_finite_toFinset_sum _ hf]
  have hsum : (∑ z ∈ hf.toFinset, vecNorm (v z) ^ p) / N ≤
      (d : ℝ) ^ (p / 2) * ∑ i, (∑ z ∈ hf.toFinset, |v z i| ^ p) / N := by
    refine (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun z _ ↦ window_norm_rpow_le (v z) hp0) (Nat.cast_nonneg _)).trans_eq ?_
    rw [← Finset.mul_sum, mul_div_assoc, Finset.sum_comm, Finset.sum_div]
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))]
  refine (mul_le_mul_right (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i) _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by linarith only [hp0]),
    ENNReal.ofReal_natCast]
  have hdim : (d : ℝ≥0∞) ^ (p / 2) * d ≤ (d : ℝ≥0∞) ^ (2 * p) := calc
    _ = (d : ℝ≥0∞) ^ (p / 2) * (d : ℝ≥0∞) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
    _ = (d : ℝ≥0∞) ^ (p / 2 + 1) :=
      (ENNReal.rpow_add_of_nonneg _ _ (by linarith only [hp0]) zero_le_one).symm
    _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)))
      (by linarith only [hp])
  exact mul_le_mul_left hdim _

/-- AZ Lemma l.so.window in the range `𝓡₁` of *The multifractal structure*: the cell moment of the
remainder vectors is controlled by the weighted moment of the normalized size, after multiplication
by a factor from the higher shells. The order-two statement is `window_moments_of_if`. -/
theorem window_moments_of_one_le
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Cδ₀ cb : ℝ, 1 ≤ Cδ₀ ∧ cb ∈ Set.Ioc 0 1 ∧
    ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
    ∀ M₀ : ℕ, ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N + 8 * (M₀ + 1) ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r 2 a →
    ∀ V : Window d, V.scale = residueScale n (blockLength κ M.gamma) r a →
      n + 2 ≤ V.scale → (V.rot : Mat d) = 1 →
      (∃ z : Fin d → ℤ, V.centre = (3 : ℝ) ^ (V.scale - 2) • fun i ↦ (z i : ℝ)) →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    let q := ENNReal.ofReal (2 * (16 * ((D : ℝ) + 3)) * p)
    ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r a T → IsRoot h Nstar V cV T →
    ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      (∀ α, (E.index α).Admissible D aStar) →
    ∀ (φ : (ℤ → ShellField d) → Vec d →ₗ[ℝ] H1Function V.carrier)
      (g : (ℤ → ShellField d) → Vec d →ₗ[ℝ] (Vec d → Vec d)),
      (∀ ω ξ, IsAdmissiblePair V (coeffField M.nu V.scale ω) (φ ω ξ) (g ω ξ)) →
      (∀ ω ξ, normalizedSize (sigmaBar M) Cδ V.scale V.carrier (φ ω ξ).toFun (g ω ξ) ≤
        Y ω * ENNReal.ofReal (vecNorm ξ)) →
    ∀ (v : (ℤ → ShellField d) → (Fin d → ℤ) → Vec d),
      (∀ ω z, z ∈ cellIndex d n (V.scale - 2) → ∀ ξ,
        vecDot (v ω z) ξ = vecDot e' (volumeAverageVec
          (cube (V.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) (φ ω ξ).grad)) →
    ∀ X : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaGT M V.scale] X →
      (∫⁻ ω, X ω ^ p * ENNReal.ofReal ((∑ᶠ z ∈ cellIndex d n (V.scale - 2),
        vecNorm (v ω z) ^ p) / (cellIndex d n (V.scale - 2)).ncard) ∂completedLaw M) ≤
        (ENNReal.ofReal C * eLpNorm X q (completedLaw M) *
          E.norm CX (radiusProfile Ct p M.gamma rs) q) ^ p * structureFunction M n e e' p V.scale := by
  obtain ⟨Cδ₀, cb, hCδ₀, hcb, hW⟩ := t_wt_moments_b_of_one_le d hd cstar κ hcstar hκ
  refine ⟨Cδ₀, cb, hCδ₀, hcb, ?_⟩
  intro Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀ M₀
  obtain ⟨E₀, hW⟩ := hW Cδ hCδ cT hcT ε₀ δcnt CX hε₀ hδcnt hCX Nstar aStar s₀ hNstar hs₀
  refine ⟨E₀, ?_⟩
  intro Estar N D hE hN hN' hD
  obtain ⟨Cfr, hCfr, hW⟩ := hW Estar N D hE hN hN' ((Nat.le_add_right _ _).trans hD)
  refine ⟨Cfr, hCfr, ?_⟩
  intro Ct hCt
  obtain ⟨C, c₀, hC, hc₀, hW⟩ := hW Ct hCt
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨(d : ℝ) ^ 2 * C * C, c₀, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hC) hC, hc₀, ?_⟩
  intro c hc
  obtain ⟨γ₀, hγ₀, hW⟩ := hW c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR n e e' he he' r a hmono V hscale hn hrot _ h rs q
    T cV hT hroot ι _ Y E hE φ g hφ hsize v hv X hX
  have hp2 : 1 ≤ p := hr.2.2.1
  have hp' : 0 < p := zero_lt_one.trans_le hp2
  have hp : 0 ≤ p := hp'.le
  let S := fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu V.scale ω)
  obtain ⟨⟨-, hS⟩, hweighted⟩ := hW γ p hr M hM hR n e e' he he' r a 2
    (by constructor <;> norm_num) hmono V hscale
  have hXout : Measurable[outsideSigma M V] X := hX.mono le_sup_left le_rfl
  let F := E.mulOutside hXout
  have hweighted := hweighted T cV hT hroot ι (fun ω ↦ X ω * Y ω) F hE
  let s := ENNReal.ofReal (16 * ((D : ℝ) + 3) * p)
  have hs0 : 0 < s := ENNReal.ofReal_pos.2 (by positivity)
  have hq : q = 2 * s := by
    dsimp [q, s]
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have : ENNReal.HolderTriple q q s := ⟨by
    rw [hq, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  let A := eLpNorm X q (completedLaw M) * E.norm CX (radiusProfile Ct p M.gamma rs) q
  have hnorm : F.norm CX (radiusProfile Ct p M.gamma rs) s ≤ A :=
    E.norm_mulOutside_le hXout (outsideSigma_le_completedSigma M V) CX _ hs0 hqt hqt
  have hS' : (∫⁻ ω, S ω ∂M.P.toMeasure) ≤
      ENNReal.ofReal C ^ p * structureFunction M n e e' p V.scale := by
    refine hS.trans (mul_le_mul_left ?_ _)
    rw [ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hC) hp]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
      (Real.rpow_nonneg (zero_le_one.trans hC) _) (window_normalization_le_one he' hp))
  have hpt ω := window_cell_bound (p := p) hn hrot
    (coeffField_isUniformlyElliptic M.nu_pos V.scale ω
      (isDomain_window V).2.1) hp2 he' (φ ω) (g ω) (hφ ω) (hsize ω) (v ω) (hv ω)
  calc
    _ ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ (2 * p) * ((X ω * Y ω) ^ p * S ω) ∂completedLaw M := by
      refine lintegral_mono fun ω ↦ (mul_le_mul_right (hpt ω) _).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
      dsimp only [S]
      ac_rfl
    _ ≤ (d : ℝ≥0∞) ^ (2 * p) * ((ENNReal.ofReal C * A) ^ p *
        (ENNReal.ofReal C ^ p * structureFunction M n e e' p V.scale)) := by
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))]
      exact mul_le_mul_right (hweighted.trans (mul_le_mul'
        (ENNReal.rpow_le_rpow (mul_le_mul_right hnorm _) hp) hS')) _
    _ = _ := by
      have hd2 : ENNReal.ofReal ((d : ℝ) ^ 2 * C * C) =
          (d : ℝ≥0∞) ^ (2 : ℝ) * ENNReal.ofReal C * ENNReal.ofReal C := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.rpow_two]
      rw [hd2, ENNReal.rpow_mul]
      simp only [A, ENNReal.mul_rpow_of_nonneg _ _ hp]
      ac_rfl

/-- AZ Lemma l.so.window. The cell moment of the remainder vectors is controlled by the weighted
moment of the normalized size, after multiplication by a factor from the higher shells. -/
theorem window_moments_of_if (hW : AnomalousScaling.Interfaces.WeightedMomentsBStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Cδ₀ cb : ℝ, 1 ≤ Cδ₀ ∧ cb ∈ Set.Ioc 0 1 ∧
    ∀ Cδ : ℝ, Cδ₀ ≤ Cδ → ∀ cT ∈ Set.Ioc (0 : ℝ) cb,
    ∀ ε₀ δcnt CX : ℝ, ε₀ ∈ Set.Ioc 0 (1 / 4) → δcnt ∈ Set.Ioc 0 1 → 1 ≤ CX →
    ∀ (Nstar aStar : ℕ) (s₀ : ℝ), 1 ≤ Nstar → s₀ ∈ Set.Ioc 0 (1 / 32) →
    ∀ M₀ : ℕ, ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N + 8 * (M₀ + 1) ≤ D →
    ∃ Cfr : ℝ, 1 ≤ Cfr ∧ ∀ Ct : ℝ, Cfr ≤ Ct →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ), AlmostMonotone M n e e' p κ r 2 a →
    ∀ V : Window d, V.scale = residueScale n (blockLength κ M.gamma) r a →
      n + 2 ≤ V.scale → (V.rot : Mat d) = 1 →
      (∃ z : Fin d → ℤ, V.centre = (3 : ℝ) ^ (V.scale - 2) • fun i ↦ (z i : ℝ)) →
    let h := (blockLength κ M.gamma).toNat
    let rs := rStar cT cstar M.gamma h
    let q := ENNReal.ofReal (2 * (16 * ((D : ℝ) + 3)) * p)
    ∀ (T : Finset ℤ) (cV : ℤ), IsAdapted n h r a T → IsRoot h Nstar V cV T →
    ∀ (ι : Type) [Countable ι] (Y : (ℤ → ShellField d) → ℝ≥0∞)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      (∀ α, (E.index α).Admissible D aStar) →
    ∀ (φ : (ℤ → ShellField d) → Vec d →ₗ[ℝ] H1Function V.carrier)
      (g : (ℤ → ShellField d) → Vec d →ₗ[ℝ] (Vec d → Vec d)),
      (∀ ω ξ, IsAdmissiblePair V (coeffField M.nu V.scale ω) (φ ω ξ) (g ω ξ)) →
      (∀ ω ξ, normalizedSize (sigmaBar M) Cδ V.scale V.carrier (φ ω ξ).toFun (g ω ξ) ≤
        Y ω * ENNReal.ofReal (vecNorm ξ)) →
    ∀ (v : (ℤ → ShellField d) → (Fin d → ℤ) → Vec d),
      (∀ ω z, z ∈ cellIndex d n (V.scale - 2) → ∀ ξ,
        vecDot (v ω z) ξ = vecDot e' (volumeAverageVec
          (cube (V.centre + (3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n) (φ ω ξ).grad)) →
    ∀ X : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaGT M V.scale] X →
      (∫⁻ ω, X ω ^ p * ENNReal.ofReal ((∑ᶠ z ∈ cellIndex d n (V.scale - 2),
        vecNorm (v ω z) ^ p) / (cellIndex d n (V.scale - 2)).ncard) ∂completedLaw M) ≤
        (ENNReal.ofReal C * eLpNorm X q (completedLaw M) *
          E.norm CX (radiusProfile Ct p M.gamma rs) q) ^ p * structureFunction M n e e' p V.scale := by
  have := hW
  have H := window_moments_of_one_le d hd cstar κ hcstar hκ
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.SecondOrder
