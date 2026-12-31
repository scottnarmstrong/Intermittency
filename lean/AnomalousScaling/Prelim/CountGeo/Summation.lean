module

public import AnomalousScaling.Prelim.CountGeo.Whitney

/-!
# Summing the Whitney bound

AZ, proof of Lemma `l.pre.count`, end of Step 2 (`sections/05-preliminaries.tex:267`): a bound
`𝔍(Q;b,σ) ≤ A 3^{12s(l-l')}`, `s = 2^{-8}`, on the cubes `Q ∈ 𝒲_{ι,l'}`, `ι ≤ l`, inside
`U_l(x)` gives `ℰ_{1/32}(U_l(x);b,σ)² ≤ C A`, by `(e.pre.whitney)`. The paper applies it with
`b = a_m - (k_m - k_l)_{U_l(x)}`, `σ = σ̄_l`, so that the left side is `e_l(x;m)²`.
`pre_count_error_le_of_whitney_s` is the argument for any index `s` and exponent `e < 2s`; the
statement of AZ is its case `s = 1/32`, `e = 12/256`.
-/

public section

open Homogenization
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- A geometric bound termwise gives a geometric bound on the sum in `[0,∞]`. -/
theorem tsum_ofReal_geometric_le {B ρ : ℝ} (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    {f : ℕ → ℝ≥0∞} (hf : ∀ n, f n ≤ ENNReal.ofReal (B * ρ ^ n)) :
    ∑' n, f n ≤ ENNReal.ofReal (B * (1 - ρ)⁻¹) := by
  have h := (hasSum_geometric_of_lt_one hρ0 hρ).mul_left B
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hB (pow_nonneg hρ0 n))
    h.summable]
  exact ENNReal.tsum_le_tsum hf

/-- **The summation of `(e.pre.whitney)`** (`05:267`) for any index `s` and Whitney exponent
`e < 2s`: a bound `𝔍(Q;b,σ) ≤ A 3^{e(l-l')}` on the cubes `Q ∈ 𝒲_{ι,l'}`, `ι ≤ l`, inside `U_l(x)`
gives `ℰ_s(U_l(x);b,σ)² ≤ C A`. -/
theorem pre_count_error_le_of_whitney_s (d : ℕ) [NeZero d] (Cd : ℝ) (hCd : 100 ≤ Cd) (s e : ℝ)
    (hs : 0 < s) (he : e ≤ 1 / 2) (hes : e < 2 * s) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : Finset ℤ) (x : Vec d) (l : ℤ),
      ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ b : CoeffField d,
        IsUniformlyElliptic (rotCube R (pathCentre T l x) l) b → ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 0 ≤ A →
          (∀ ι ≤ l, ∀ l' : ℤ, ∀ y ∈ whitneyCentres Cd T x ι l',
            cube y l' ⊆ cube (pathCentre T l x) l →
              coarseJ (rotCube R y l') b σ ≤ A * (3 : ℝ) ^ (e * ((l : ℝ) - l'))) →
          homogErrorS s R (pathCentre T l x) l b σ ^ 2 ≤ C * A := by
  obtain ⟨C₀, hC₀, H⟩ := pre_whitney d Cd hCd
  set ρ : ℝ := (3 : ℝ) ^ (-(1 / 2) : ℝ) with hρdef
  set q : ℝ := (3 : ℝ) ^ (-(2 * s) : ℝ) with hqdef
  set τ : ℝ := (3 : ℝ) ^ e with hτdef
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos three_pos _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos three_pos _).le
  have hτ0 : 0 ≤ τ := (Real.rpow_pos_of_pos three_pos _).le
  have hqτ : q * τ < 1 := by
    rw [hqdef, hτdef, ← Real.rpow_add three_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hes])
  set C₁ : ℝ := C₀ * (1 - ρ)⁻¹ with hC₁
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (by linarith only [hC₀]) (inv_nonneg.2 (sub_pos.2 hρ1).le)
  refine ⟨max 1 ((1 - q) * C₁ * (1 - q * τ)⁻¹), le_max_left _ _,
    fun T x l R hR b hb σ hσ A hA hcube ↦ ?_⟩
  set x₀ := pathCentre T l x with hx₀
  have hsum := hasSum_homogErrorS_sq hR hb (s := s) hs hσ
  rw [← hqdef] at hsum
  -- the maximum of `𝔍` over `𝒬_{l-n}`
  have hmax : ∀ n : ℕ, sSup ((fun Q ↦ coarseJ Q b σ) '' triadicSubcubes R x₀ l (l - n)) ≤
      C₁ * A * τ ^ n := by
    intro n
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg hC₁0 hA) (pow_nonneg hτ0 n))
    rintro _ ⟨Q, ⟨z, hz, rfl⟩, rfl⟩
    refine (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hC₁0 hA) (pow_nonneg hτ0 n))).1 ?_
    refine (H T x l (l - n) (by lia) z hz R hR b hb σ hσ).trans ?_
    have hterm : ∀ m : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * m))) *
        (⨆ (y : Vec d) (_ : cube y (l - n - m) ⊆
            cube (x₀ + (3 : ℝ) ^ (l - n) • fun i ↦ (z i : ℝ)) (l - n))
          (_ : ∃ ι ≤ l, y ∈ whitneyCentres Cd T x ι (l - n - m)),
          ENNReal.ofReal (coarseJ (rotCube R y (l - n - m)) b σ)) ≤
        ENNReal.ofReal (A * τ ^ n * ρ ^ m) := by
      intro m
      have hsub := cube_add_cell_subset x₀ (show l - (n : ℤ) ≤ l by lia) hz
      have hS : (⨆ (y : Vec d) (_ : cube y (l - n - m) ⊆
            cube (x₀ + (3 : ℝ) ^ (l - n) • fun i ↦ (z i : ℝ)) (l - n))
          (_ : ∃ ι ≤ l, y ∈ whitneyCentres Cd T x ι (l - n - m)),
          ENNReal.ofReal (coarseJ (rotCube R y (l - n - m)) b σ)) ≤
          ENNReal.ofReal (A * (3 : ℝ) ^ (e * ((n : ℝ) + m))) := by
        refine iSup_le fun y ↦ iSup_le fun hy ↦ iSup_le fun ⟨ι, hι, hW⟩ ↦ ?_
        refine ENNReal.ofReal_le_ofReal ((hcube ι hι _ y hW (hy.trans hsub)).trans_eq ?_)
        congr 3
        push_cast
        ring
      refine (mul_le_mul_right hS _).trans ?_
      rw [← ENNReal.ofReal_mul (zpow_nonneg (by norm_num) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
      have hpow : (3 : ℝ) ^ (-((d : ℤ) * m)) * (3 : ℝ) ^ (e * ((n : ℝ) + m)) ≤
          τ ^ n * ρ ^ m := by
        rw [hτdef, hρdef, ← Real.rpow_intCast, ← Real.rpow_mul_natCast (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_add three_pos,
          ← Real.rpow_add three_pos]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast
        have : (m : ℝ) ≤ d * m := le_mul_of_one_le_left (Nat.cast_nonneg m) hd
        linarith only [this, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) m)]
      rw [mul_left_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow hA
    refine (mul_le_mul_right (tsum_ofReal_geometric_le
      (mul_nonneg hA (pow_nonneg hτ0 n)) hρ0 hρ1 hterm) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by linarith only [hC₀]), hC₁]
    congr 1
    ring
  have hgeo := (hasSum_geometric_of_lt_one (mul_nonneg hq0 hτ0) hqτ).mul_left ((1 - q) * C₁ * A)
  have hle := hasSum_le (fun n : ℕ ↦ ?_) hsum hgeo
  · refine hle.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hA
  have hqn : (3 : ℝ) ^ (-(2 * s) * (n : ℝ)) = q ^ n := by
    rw [hqdef, ← Real.rpow_mul_natCast (by norm_num)]
  rw [hqn]
  refine (mul_le_mul_of_nonneg_left (hmax n)
    (mul_nonneg (sub_pos.2 hq1).le (pow_nonneg hq0 n))).trans_eq ?_
  rw [mul_pow]
  ring

/-- **The summation of `(e.pre.whitney)`** (`05:267`). -/
theorem pre_count_error_le_of_whitney (d : ℕ) [NeZero d] (Cd : ℝ) (hCd : 100 ≤ Cd) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : Finset ℤ) (x : Vec d) (l : ℤ),
      ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ b : CoeffField d,
        IsUniformlyElliptic (rotCube R (pathCentre T l x) l) b → ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 0 ≤ A →
          (∀ ι ≤ l, ∀ l' : ℤ, ∀ y ∈ whitneyCentres Cd T x ι l',
            cube y l' ⊆ cube (pathCentre T l x) l →
              coarseJ (rotCube R y l') b σ ≤ A * (3 : ℝ) ^ (12 / 256 * ((l : ℝ) - l'))) →
          homogErrorS (1 / 32) R (pathCentre T l x) l b σ ^ 2 ≤ C * A :=
  pre_count_error_le_of_whitney_s d Cd hCd (1 / 32) (12 / 256) (by norm_num) (by norm_num)
    (by norm_num)

end AnomalousScaling
