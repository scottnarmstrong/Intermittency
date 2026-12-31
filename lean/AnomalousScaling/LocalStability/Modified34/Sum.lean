module

public import AnomalousScaling.LocalStability.Defs.Field
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.Error
public import Algsuperdiff.Section3.Disorder.Cstar
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.LocalStability.Defs.Quantities
import AnomalousScaling.LocalStability.Modified12.Exterior
import AnomalousScaling.LocalStability.Modified12.ResponseSum
import AnomalousScaling.LocalStability.Modified12.Subcube
import AnomalousScaling.LocalStability.Modified34.Cube
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Root.Defs.Sigma
import AnomalousScaling.TwoLevel.Dipole.Representer

/-!
# Summing the subdivision of the modified field

Step 4 of the proof of the modified-field estimate (AZ `sections/12-local-stability.tex:344-348`):
`ẽ_l ≤ C (ℰ_{1/64}(U_l; ·) + √γ 𝖬_l + γ |log γ|²)`.

The source's `𝖬_l² = sup_{l'' ≤ l} 3^{-(l-l'')/64} 𝖬_{l,l''}²` is replaced here by the weighted
series `locModifiedShells`, which dominates `3^{-(l-l'')/128} 𝖬_{l,l''}` for every `l'' ≤ l`
and whose moments follow from Minkowski's inequality.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `ℰ_{1/32}(U_l; ã - (k_n - k_l)_{U_l}, σ̄_l)` for the modified field of cutoffs `L ≤ n`:
the source's `ẽ_l` is `n = L` and `ẽ⁺_l` is `n = m`. -/
@[expose] noncomputable def locModifiedError [NeZero d] (M : ABKModel d) (z' : Vec d)
    (L' L n l : ℤ) (ω : ℤ → ShellField d) : ℝ :=
  homogErrorS (1 / 32) 1 z' l
    (fun y ↦ patchCoeffFine M.nu (sigmaBar M) (cube z' L') L' L n ω y -
      volumeAverageMat (cube z' l) (TwoLevel.shellBand ω l n))
    (sigmaBar M l)

/-- The weighted series of shell sizes on `U_l` which plays the role of `𝖬_l`. -/
@[expose] noncomputable def locModifiedShells (γ : ℝ) (z' : Vec d) (l n : ℤ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (∑' t : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((t : ℝ) / 128))) *
      Root.shellSize γ (l - t) (cube z' l) (ω (l - t))) +
    ∑ k ∈ Finset.Ioc l n, ENNReal.ofReal ((3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l))) *
      Root.shellSize γ k (cube z' l) (ω k)

/-- `𝖬_{l,s} ≤ 3^{(l-s)/128} 𝖬_l`. -/
private theorem modified_shells_dominate (γ : ℝ) (z' : Vec d) {l n s : ℤ} (hs : s ≤ l)
    (ω : ℤ → ShellField d) (hfin : locModifiedShells γ z' l n ω ≠ ⊤) :
    (∑ k ∈ Finset.Ioc s l, (Root.shellSize γ k (cube z' l) (ω k)).toReal) +
        (∑ k ∈ Finset.Ioc l n, (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l)) *
          (Root.shellSize γ k (cube z' l) (ω k)).toReal) ≤
      (3 : ℝ) ^ (((l : ℝ) - s) / 128) * (locModifiedShells γ z' l n ω).toReal := by
  set F : ℤ → ℝ≥0∞ := fun k ↦ Root.shellSize γ k (cube z' l) (ω k) with hF
  set w : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (-(1 - γ) * ((k : ℝ) - l)) with hw
  have hsl : (0 : ℝ) ≤ ((l : ℝ) - s) / 128 :=
    div_nonneg (sub_nonneg.2 (by exact_mod_cast hs)) (by norm_num)
  set Q : ℝ := (3 : ℝ) ^ (((l : ℝ) - s) / 128) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (by norm_num) hsl
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
  have himage : Finset.Ioc s l = (Finset.range (l - s).toNat).image fun t : ℕ ↦ l - (t : ℤ) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
    constructor
    · exact fun h ↦ ⟨(l - k).toNat, by omega, by omega⟩
    · rintro ⟨t, ht, rfl⟩
      omega
  have hlow : ∑ k ∈ Finset.Ioc s l, F k ≤ ENNReal.ofReal Q *
      ∑' t : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((t : ℝ) / 128))) * F (l - t) := by
    rw [himage, Finset.sum_image fun a _ b _ h ↦ by omega, ← ENNReal.tsum_mul_left]
    refine (Finset.sum_le_sum fun t ht ↦ ?_).trans (ENNReal.sum_le_tsum _)
    rw [Finset.mem_range] at ht
    have htR : (t : ℝ) ≤ (l : ℝ) - s := by exact_mod_cast (show (t : ℤ) ≤ l - s by omega)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hQ0, hQ, ← Real.rpow_add three_pos]
    refine le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2
      (Real.one_le_rpow (by norm_num) ?_))
    linarith only [htR]
  have htot : (∑ k ∈ Finset.Ioc s l, F k) + ∑ k ∈ Finset.Ioc l n, ENNReal.ofReal (w k) * F k ≤
      ENNReal.ofReal Q * locModifiedShells γ z' l n ω := by
    rw [locModifiedShells, mul_add]
    exact add_le_add hlow (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 hQ1))
  have hR : ENNReal.ofReal Q * locModifiedShells γ z' l n ω ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hne := ne_top_of_le_ne_top hR htot
  rw [ENNReal.add_ne_top] at hne
  have h := ENNReal.toReal_mono hR htot
  rw [ENNReal.toReal_add hne.1 hne.2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hQ0,
    ENNReal.toReal_sum (ENNReal.sum_ne_top.1 hne.1),
    ENNReal.toReal_sum (ENNReal.sum_ne_top.1 hne.2)] at h
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_three _)]

/-- **Step 4** (`12:344-348`): the pointwise bound for the errors of the modified fields. -/
theorem exists_locModifiedError_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 ≤ C ∧ 0 < γ₀ ∧
      ∀ M : ABKModel d, Disorder.cstar M = cstar → M.gamma ≤ γ₀ →
        ∀ (z' : Vec d) (L' L n l : ℤ), L' < l → L' ≤ L → L ≤ n → l ≤ n →
          ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
            locModifiedShells M.gamma z' l n ω ≠ ⊤ →
              locModifiedError M z' L' L n l ω ≤
                C * (TwoLevel.cubeError M (1 / 64) z' l n ω +
                  Real.sqrt M.gamma * (locModifiedShells M.gamma z' l n ω).toReal +
                  M.gamma * |Real.log M.gamma| ^ 2) := by
  obtain ⟨C₃, γ₃, hC₃, hγ₃, hstep⟩ := exists_modified_coarseJ_patch_le d hc
  obtain ⟨Cr, γr, -, hγr, hroot⟩ := Root.sigmaBar_root_bounds d hc
  obtain ⟨A₀, -, hcount⟩ := modified_patch_subdivision_fraction d
  set A : ℝ := max 1 (3 * A₀) with hA
  have hA0 : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  set cext : ℝ := (1 - (3 : ℝ) ^ (-1 / 32 : ℝ))⁻¹ with hcext
  set C₁ : ℝ := max cext (C₃ * 128 ^ 2) with hC₁
  have hC₁0 : 0 ≤ C₁ := (mul_nonneg hC₃ (by norm_num)).trans (le_max_right _ _)
  set r : ℝ := (3 : ℝ) ^ (-(1 / 32) : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_three _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set K : ℝ := 2 * A * C₁ * (1 - r)⁻¹ with hK
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hA0) hC₁0) (inv_nonneg.2 (sub_pos.2 hr1).le)
  refine ⟨Real.sqrt K, min (min γ₃ γr) (1 / 192), Real.sqrt_nonneg _,
    lt_min (lt_min hγ₃ hγr) (by norm_num), ?_⟩
  intro M hcs hγ z' L' L n l hL'l hL'L hLn hln ω hω hfin
  classical
  have hγ0 : 0 < M.gamma := M.shellPrefix.gamma_pos
  have hγ192 : M.gamma ≤ 1 / 192 := hγ.trans (min_le_right _ _)
  have hγ₃' : M.gamma ≤ γ₃ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγr' : M.gamma ≤ γr := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmono : ∀ a b : ℤ, a ≤ b → sigmaBar M a ≤ 2 * sigmaBar M b := fun a b h ↦
    (hroot M hcs hγr' a b h).2.1
  set Λ : ℝ := |Real.log M.gamma| ^ 2 with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have h1 : Real.log M.gamma ≤ -1 := by
      rw [Real.log_le_iff_le_exp hγ0]
      refine hγ192.trans ?_
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
    exact one_le_pow₀ (le_trans (by linarith only [h1]) (neg_le_abs _))
  set σ := sigmaBar M l with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M l).2
  set W' := cube z' L' with hW'
  set H := volumeAverageMat (cube z' l) (TwoLevel.shellBand ω l n) with hH
  set b : CoeffField d := fun y ↦ patchCoeff M.nu (sigmaBar M) W' L' n ω y - H with hb
  set E : ℝ := TwoLevel.cubeError M (1 / 64) z' l n ω with hE
  have hEdef : E = homogErrorS (1 / 64) 1 z' l (fun y ↦ coeffField M.nu n ω y - H) σ := by
    simp only [hE, TwoLevel.cubeError, ite_eq_left hln, min_eq_left hln, ← hH, ← hσdef]
  have hE0 : 0 ≤ E := hEdef ▸ homogErrorS_nonneg (by norm_num) _ _ _ _ _
  set N : ℝ := (locModifiedShells M.gamma z' l n ω).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  set X : ℝ := E ^ 2 + M.gamma * N ^ 2 + M.gamma ^ 2 * Λ ^ 2 with hX
  have hX0 : 0 ≤ X :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hγ0.le (sq_nonneg _))) (by positivity)
  have hbell : ∀ U : Set (Vec d), Bornology.IsBounded U → IsUniformlyElliptic U b := fun U hU ↦
    modified_isUniformlyElliptic M hmono W' _ L' l n ω hU
  have hball : ∀ (x : Vec d) (k : ℤ), Bornology.IsBounded (cube x k) := fun x k ↦
    (show cube x k = Metric.ball x ((3 : ℝ) ^ k / 2) from
      TwoLevel.azDipole_cube_eq_ball x k) ▸ Metric.isBounded_ball
  have haell : IsUniformlyElliptic (cube z' l) (fun y ↦ coeffField M.nu n ω y - H) := by
    have : IsFiniteMeasure (volume.restrict (cube z' l)) :=
      isFiniteMeasure_restrict.2 (hball z' l).measure_lt_top.ne
    have hskew : matTranspose (-H) = - -H := by
      have h := modified_centre_skew ω l n (cube z' l)
      change Matrix.transpose _ = _
      rw [Matrix.transpose_neg]
      exact congrArg Neg.neg h
    simpa only [sub_eq_add_neg] using IsUniformlyElliptic.add_constant_skew
      (coeffField_isUniformlyElliptic M.nu_pos n ω (hball z' l)) hskew
  -- a stopped cube of scale `s`
  have hstop : ∀ (s : ℤ), s ≤ l → ∀ w ∈ cellIndex d s l,
      let P := rotCube (1 : Mat d) (z' + (3 : ℝ) ^ s • fun i ↦ (w i : ℝ)) s
      (Disjoint P (patch W' L') ∨ ∀ y ∈ P, (3 : ℝ) ^ (s + 1) ≤ patchRadius W' L' y) →
        coarseJ P b σ ≤ C₁ * (3 : ℝ) ^ (((l : ℝ) - s) / 32) * X := by
    intro s hs w hw P halt
    set Δ : ℝ := (l : ℝ) - s with hΔ
    have hΔ0 : 0 ≤ Δ := sub_nonneg.2 (by exact_mod_cast hs)
    have h3 : 0 ≤ (3 : ℝ) ^ (Δ / 32) := Real.rpow_nonneg zero_le_three _
    rcases halt with hout | hrad
    · have h := modified_coarseJ_exterior_le (ν := M.nu) hσ (sigmaBar M) W' L' n n hs z' ω H
        ⟨w, hw, rfl⟩ hout haell
      rw [patchCoeffFine_self, ← hEdef, Int.cast_sub, ← hΔ, ← hcext] at h
      refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) h3) ?_
        (sq_nonneg _) (mul_nonneg hC₁0 h3))
      rw [hX, add_assoc]
      exact le_add_of_nonneg_right
        (add_nonneg (mul_nonneg hγ0.le (sq_nonneg _)) (by positivity))
    · have hP : P = cube (z' + (3 : ℝ) ^ s • fun i ↦ (w i : ℝ)) s := compare_rotCube_one _ _
      have hsub : cube (z' + (3 : ℝ) ^ s • fun i ↦ (w i : ℝ)) s ⊆ cube z' l := by
        have h := perturb_subcube_subset (1 : Mat d) z' hs hw
        rwa [compare_rotCube_one, compare_rotCube_one] at h
      rw [hP] at hrad ⊢
      set g : ℝ := (3 : ℝ) ^ (Δ / 128) with hg
      have hg0 : 0 ≤ g := Real.rpow_nonneg zero_le_three _
      have h := hstep M hcs hγ₃' z' _ L' l n s hL'l hln hsub hrad ω hω (g * N)
        (modified_shells_dominate M.gamma z' hs ω hfin)
      rw [← hΔ, ← hΛ] at h
      refine h.trans ?_
      have hg2 : g ^ 2 = (3 : ℝ) ^ (Δ / 64) := by
        rw [hg, ← Real.rpow_mul_natCast zero_le_three]
        congr 1
        push_cast
        ring
      have hlin : 1 + Δ ≤ 128 * g := by
        have h1 : Δ / 128 * Real.log 3 + 1 ≤ g := by
          rw [hg, Real.rpow_def_of_pos three_pos, mul_comm (Real.log 3)]
          exact Real.add_one_le_exp _
        have h2 : (1 : ℝ) ≤ Real.log 3 := by
          rw [Real.le_log_iff_exp_le three_pos]
          exact Real.exp_one_lt_d9.le.trans (by norm_num)
        have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg hΔ0 (by norm_num : (0 : ℝ) ≤ 128))
        linarith only [h1, h4]
      have hsum : Δ + Λ ≤ 128 * g * Λ := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hlin (zero_le_one.trans hΛ1))
        rw [add_mul, one_mul, add_comm Δ]
        exact add_le_add le_rfl (le_mul_of_one_le_right hΔ0 hΛ1)
      have hbr : M.gamma ^ 2 * (Δ + Λ) ^ 2 + M.gamma * (g * N) ^ 2 ≤
          128 ^ 2 * g ^ 2 * X := by
        have h1 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg hΔ0 (zero_le_one.trans hΛ1)) hsum 2)
          (sq_nonneg M.gamma)
        have h2 : M.gamma * (g * N) ^ 2 ≤ 128 ^ 2 * g ^ 2 * (M.gamma * N ^ 2) := by
          rw [mul_pow, mul_left_comm, mul_assoc]
          exact le_mul_of_one_le_left
            (mul_nonneg (sq_nonneg _) (mul_nonneg hγ0.le (sq_nonneg _))) (by norm_num)
        refine (add_le_add h1 h2).trans ?_
        rw [show M.gamma ^ 2 * (128 * g * Λ) ^ 2 = 128 ^ 2 * g ^ 2 * (M.gamma ^ 2 * Λ ^ 2) by
          ring, ← mul_add, add_comm]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (sq_nonneg _))
        rw [hX, add_assoc]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have hexp : (3 : ℝ) ^ (3 * M.gamma * Δ) * (3 : ℝ) ^ (Δ / 64) ≤ (3 : ℝ) ^ (Δ / 32) := by
        rw [← Real.rpow_add three_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h1 := mul_le_mul_of_nonneg_right hγ192 hΔ0
        linarith only [h1]
      have h3γ : 0 ≤ (3 : ℝ) ^ (3 * M.gamma * Δ) := Real.rpow_nonneg zero_le_three _
      refine (mul_le_mul_of_nonneg_left hbr (mul_nonneg hC₃ h3γ)).trans ?_
      rw [hg2]
      calc C₃ * (3 : ℝ) ^ (3 * M.gamma * Δ) * (128 ^ 2 * (3 : ℝ) ^ (Δ / 64) * X)
          = C₃ * 128 ^ 2 * ((3 : ℝ) ^ (3 * M.gamma * Δ) * (3 : ℝ) ^ (Δ / 64)) * X := by ring
        _ ≤ C₁ * (3 : ℝ) ^ (Δ / 32) * X :=
          mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hexp
            (mul_nonneg h3γ (Real.rpow_nonneg zero_le_three _)) hC₁0) hX0
  -- the subdivision of a triadic subcube of `U_l`
  have hsubcube : ∀ (j : ℤ), j ≤ l → ∀ z ∈ cellIndex d j l,
      coarseJ (cube (z' + (3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) j) b σ ≤
        2 * A * C₁ * (3 : ℝ) ^ (((l : ℝ) - j) / 32) * X := by
    intro j hj z hz
    set c := z' + (3 : ℝ) ^ j • fun i ↦ (z i : ℝ) with hcdef
    set Y : ℝ := C₁ * (3 : ℝ) ^ (((l : ℝ) - j) / 32) * X with hY
    have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg hC₁0 (Real.rpow_nonneg zero_le_three _)) hX0
    have hterm : ∀ m : ℕ, ENNReal.ofReal ((((3 : ℝ) ^ d)⁻¹) ^ m) *
        ∑ Q ∈ (modifiedPatchCandidates W' L' c (originCube d j) m).filter
          (modifiedPatchStops W' L' c),
          ENNReal.ofReal (coarseJ (translateSet c (openCubeSet Q)) b σ) ≤
        ENNReal.ofReal (A * Y * (1 / 2) ^ m) := by
      intro m
      set F := (modifiedPatchCandidates W' L' c (originCube d j) m).filter
        (modifiedPatchStops W' L' c) with hF
      set B : ℝ := Y * ((3 : ℝ) ^ (1 / 32 : ℝ)) ^ m with hB
      have hB0 : 0 ≤ B := mul_nonneg hY0 (pow_nonneg (Real.rpow_nonneg zero_le_three _) _)
      have hQ : ∀ Q ∈ F, coarseJ (translateSet c (openCubeSet Q)) b σ ≤ B := by
        intro Q hQ
        obtain ⟨hQc, hQs⟩ := Finset.mem_filter.1 hQ
        have hscale : Q.scale = j - m := scale_eq_sub_of_mem_descendantsAtDepth
          (modifiedPatchCandidates_subset _ _ _ _ _ hQc)
        obtain ⟨w, hw, heq⟩ := modified_candidate_mem_triadicSubcubes W' L' z' hj hz m hQc
        rw [← hcdef] at heq
        unfold modifiedPatchStops at hQs
        rw [heq, hscale] at hQs
        rw [heq]
        refine (hstop (j - m) (by omega) w hw hQs).trans_eq ?_
        have h3 : (3 : ℝ) ^ (((l : ℝ) - ((j - m : ℤ) : ℝ)) / 32) =
            (3 : ℝ) ^ (((l : ℝ) - j) / 32) * ((3 : ℝ) ^ (1 / 32 : ℝ)) ^ m := by
          rw [← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_add three_pos]
          congr 1
          push_cast
          ring
        rw [h3, hB, hY]
        ring
      have hcard := (hcount z' c L' (originCube d j) m).2
      simp only [← hW', ← hF] at hcard
      have hw0 : 0 ≤ (((3 : ℝ) ^ d)⁻¹) ^ m := by positivity
      refine (mul_le_mul' le_rfl (Finset.sum_le_card_nsmul F _ (ENNReal.ofReal B)
        fun Q h ↦ ENNReal.ofReal_le_ofReal (hQ Q h))).trans ?_
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast F.card,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hw0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hcard hB0).trans ?_
      have hhalf : (3⁻¹ : ℝ) * (3 : ℝ) ^ (1 / 32 : ℝ) ≤ 1 / 2 := by
        have h : (3 : ℝ) ^ (1 / 32 : ℝ) ≤ 3 / 2 := by
          refine le_of_pow_le_pow_left₀ (n := 32) (by norm_num) (by norm_num) ?_
          rw [← Real.rpow_mul_natCast zero_le_three]
          norm_num
        linarith only [h]
      have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg zero_le_three _))
        hhalf m
      rw [mul_pow] at h
      calc A * (3⁻¹ : ℝ) ^ m * B
          = A * Y * ((3⁻¹ : ℝ) ^ m * ((3 : ℝ) ^ (1 / 32 : ℝ)) ^ m) := by rw [hB]; ring
        _ ≤ A * Y * (1 / 2) ^ m := mul_le_mul_of_nonneg_left h (mul_nonneg hA0 hY0)
    have hsum := (modified_coarseJ_le_stopped_sum z' c L' j (hbell _ (hball c j)) hσ).trans
      (ENNReal.tsum_le_tsum hterm)
    rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg (mul_nonneg hA0 hY0) (by positivity))
        (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hA0 hY0) zero_le_two)] at hsum
    exact hsum.trans_eq (by rw [hY]; ring)
  -- the weights of `ℰ_{1/32}`
  have hsq : homogErrorS (1 / 32) 1 z' l b σ ^ 2 ≤ K * X := by
    have hrot : IsUniformlyElliptic (rotCube (1 : Mat d) z' l) b := by
      rw [compare_rotCube_one]
      exact hbell _ (hball z' l)
    have hs := hasSum_homogErrorS_sq (R := (1 : Mat d)) (one_mem _) hrot
      (s := 1 / 32) (by norm_num) hσ
    have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (2 * A * C₁ * X)
    refine (hasSum_le (fun m ↦ ?_) hs hg).trans_eq (by rw [hK]; ring)
    set B : ℝ := 2 * A * C₁ * (3 : ℝ) ^ ((m : ℝ) / 32) * X with hB
    have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hA0) hC₁0)
      (Real.rpow_nonneg zero_le_three _)) hX0
    have hsup : sSup ((fun Q ↦ coarseJ Q b σ) '' triadicSubcubes (1 : Mat d) z' l (l - m)) ≤ B := by
      refine Real.sSup_le ?_ hB0
      rintro _ ⟨Q, ⟨z, hz, rfl⟩, rfl⟩
      change coarseJ (rotCube (1 : Mat d) _ _) b σ ≤ B
      rw [compare_rotCube_one]
      refine (hsubcube (l - m) (by omega) z hz).trans_eq ?_
      rw [hB, Int.cast_sub, sub_sub_cancel, Int.cast_natCast]
    have hw1 : 1 - (3 : ℝ) ^ (-(2 * (1 / 32)) : ℝ) ≤ 1 :=
      sub_le_self _ (Real.rpow_nonneg zero_le_three _)
    have hw0 : 0 ≤ 1 - (3 : ℝ) ^ (-(2 * (1 / 32)) : ℝ) :=
      sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    have h3 : 0 ≤ (3 : ℝ) ^ (-(2 * (1 / 32)) * (m : ℝ)) := Real.rpow_nonneg zero_le_three _
    refine (mul_le_mul_of_nonneg_left hsup (mul_nonneg hw0 h3)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h3 hw1) hB0).trans_eq ?_)
    have h4 : (3 : ℝ) ^ (-(2 * (1 / 32)) * (m : ℝ)) * (3 : ℝ) ^ ((m : ℝ) / 32) = r ^ m := by
      rw [hr, ← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_add three_pos]
      congr 1
      ring
    rw [hB, ← h4]
    ring
  have hfinal : homogErrorS (1 / 32) 1 z' l b σ ≤
      Real.sqrt K * (E + Real.sqrt M.gamma * N + M.gamma * Λ) := by
    have h0 : 0 ≤ E + Real.sqrt M.gamma * N + M.gamma * Λ :=
      add_nonneg (add_nonneg hE0 (mul_nonneg (Real.sqrt_nonneg _) hN0))
        (mul_nonneg hγ0.le (zero_le_one.trans hΛ1))
    have hXle : X ≤ (E + Real.sqrt M.gamma * N + M.gamma * Λ) ^ 2 := by
      have ha := hE0
      have hb' : 0 ≤ Real.sqrt M.gamma * N := mul_nonneg (Real.sqrt_nonneg _) hN0
      have hc' : 0 ≤ M.gamma * Λ := mul_nonneg hγ0.le (zero_le_one.trans hΛ1)
      have hbsq : (Real.sqrt M.gamma * N) ^ 2 = M.gamma * N ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hγ0.le]
      rw [hX, ← hbsq, ← mul_pow]
      nlinarith only [mul_nonneg ha hb', mul_nonneg ha hc', mul_nonneg hb' hc']
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) h0) ?_
    rw [mul_pow, Real.sq_sqrt hK0]
    exact hsq.trans (mul_le_mul_of_nonneg_left hXle hK0)
  rw [locModifiedError, patchCoeffFine_eq_patchCoeff hL'L hLn]
  exact hfinal

end AnomalousScaling.LocalStability
