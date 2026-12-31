module

public import AnomalousScaling.Prelim.CountGeo.Family
public import AnomalousScaling.Prelim.CountGeo.ShellSize
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.coeffField
public import Algsuperdiff.Assumptions.ShellField.J2Observable

/-!
# The local variables `Z_ι`, `Ξ_l`, `ζ_{l,k}`, `Ψ_l` of the count

AZ, proof of Lemma `l.pre.count`, Step 2 (`sections/05-preliminaries.tex:251-254`), with
`s = 2^{-8}` (`countPsi`, `countZ`, `countXi`; the general-`s` versions `countPsiS`, `countZS`,
`countXiS` serve other exponents), for the unrotated paths (the paper reduces to `R = I` by the pull-back, `05:237`).
The effective diffusivities `σ̄_l` enter as variables. The series are taken in `[0,∞]`.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- `ζ_{l,k} = 3^{-γk} sup_{U_l(x)} (|j_k| + 3^k |∇j_k| + 3^{2k} |∇²j_k|)`, with the norms of
Assumption `a.shells` (iii). -/
@[expose] noncomputable def countZeta (γ : ℝ) (T : Finset ℤ) (ω : ℤ → ShellField d) (x : Vec d)
    (l k : ℤ) : ℝ≥0∞ :=
  countShellSup γ k (cube (pathCentre T l x) l) (ω k)

/-- `Ψ_l = γ ∑_{k ∈ ℤ} 3^{-2s|l-k|} ζ_{l,k}²`, for any exponent `s`. -/
noncomputable abbrev countPsiS (s γ : ℝ) (T : Finset ℤ) (ω : ℤ → ShellField d) (x : Vec d)
    (l : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal γ * ∑' k : ℤ,
    ENNReal.ofReal ((3 : ℝ) ^ (-(2 * s * |(l : ℝ) - k|))) * countZeta γ T ω x l k ^ 2

/-- `Z_ι = ∑_{l' < ι} 3^{-s(ι-l')} max_{Q ∈ 𝒲_{ι,l'}} E_Q²`, where
`E_Q = ℰ_s(Q; a_{l'-2}, σ̄_{l'-2})` (here `l' = ι - 1 - n`), for any exponent `s`. -/
noncomputable abbrev countZS [NeZero d] (s Cd ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ)
    (ω : ℤ → ShellField d) (x : Vec d) (ι : ℤ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))) *
    ⨆ y ∈ whitneyCentres Cd T x ι (ι - 1 - n),
      ENNReal.ofReal (homogErrorS s 1 y (ι - 1 - n)
        (fun z ↦ coeffField ν (ι - 1 - n - 2) ω z) (σbar (ι - 1 - n - 2)) ^ 2)

/-- `Ξ_l = ∑_{ι ≤ l} 3^{-s(l-ι)} Z_ι` (here `ι = l - n`), for any exponent `s`. -/
noncomputable abbrev countXiS [NeZero d] (s Cd ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ)
    (ω : ℤ → ShellField d) (x : Vec d) (l : ℤ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-(s * (n : ℝ)))) * countZS s Cd ν σbar T ω x (l - n)

/-- `Ψ_l` of AZ, `s = 2^{-8}`. -/
@[expose] noncomputable def countPsi (γ : ℝ) (T : Finset ℤ) (ω : ℤ → ShellField d) (x : Vec d)
    (l : ℤ) : ℝ≥0∞ :=
  countPsiS (1 / 256) γ T ω x l

/-- `Z_ι` of AZ, `s = 2^{-8}`. -/
@[expose] noncomputable def countZ [NeZero d] (Cd ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ)
    (ω : ℤ → ShellField d) (x : Vec d) (ι : ℤ) : ℝ≥0∞ :=
  countZS (1 / 256) Cd ν σbar T ω x ι

/-- `Ξ_l` of AZ, `s = 2^{-8}`. -/
@[expose] noncomputable def countXi [NeZero d] (Cd ν : ℝ) (σbar : ℤ → ℝ) (T : Finset ℤ)
    (ω : ℤ → ShellField d) (x : Vec d) (l : ℤ) : ℝ≥0∞ :=
  countXiS (1 / 256) Cd ν σbar T ω x l

/-- **`05:255`** for any exponent `s`: `E_Q² ≤ 3^{s(l-l')} Ξ_l` for `Q ∈ 𝒲_{ι,l'}`, `ι ≤ l`. -/
theorem ofReal_homogErrorS_sq_le_countXiS [NeZero d] (s : ℝ) {Cd : ℝ} (hCd : 100 ≤ Cd) (ν : ℝ)
    (σbar : ℤ → ℝ) (T : Finset ℤ) (ω : ℤ → ShellField d) (x : Vec d) {ι l l' : ℤ} (hι : ι ≤ l)
    {y : Vec d} (hy : y ∈ whitneyCentres Cd T x ι l') :
    ENNReal.ofReal (homogErrorS s 1 y l' (fun z ↦ coeffField ν (l' - 2) ω z)
        (σbar (l' - 2)) ^ 2) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s * ((l : ℝ) - l'))) * countXiS s Cd ν σbar T ω x l := by
  have h5 := add_five_le_of_mem_whitneyCentres hCd hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ι - 1 - n = l' := ⟨(ι - 1 - l').toNat, by lia⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, l - m = ι := ⟨(l - ι).toNat, by lia⟩
  set E := ENNReal.ofReal (homogErrorS s 1 y l' (fun z ↦ coeffField ν (l' - 2) ω z)
    (σbar (l' - 2)) ^ 2) with hE
  have hZ : ENNReal.ofReal ((3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))) * E ≤
      countZS s Cd ν σbar T ω x ι := by
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [hn]
    gcongr
    exact le_iSup₂_of_le y hy le_rfl
  have hXi : ENNReal.ofReal ((3 : ℝ) ^ (-(s * (m : ℝ)))) * countZS s Cd ν σbar T ω x ι ≤
      countXiS s Cd ν σbar T ω x l := by
    refine le_trans ?_ (ENNReal.le_tsum m)
    rw [hm]
  have h := (mul_le_mul_right hZ _).trans hXi
  have hexp : (3 : ℝ) ^ (s * ((l : ℝ) - l')) * ((3 : ℝ) ^ (-(s * (m : ℝ))) *
      (3 : ℝ) ^ (-(s * ((n : ℝ) + 1)))) = 1 := by
    have hn' : (l' : ℝ) = ι - 1 - n := by rw [← hn]; push_cast; ring
    have hm' : (ι : ℝ) = l - m := by rw [← hm]; push_cast; ring
    rw [← Real.rpow_add three_pos, ← Real.rpow_add three_pos, ← Real.rpow_zero 3]
    congr 1
    rw [hn', hm']
    ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
  rw [← mul_assoc (ENNReal.ofReal ((3 : ℝ) ^ (-(s * (m : ℝ))))),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), hexp, ENNReal.ofReal_one, one_mul]

/-- **`05:255`**: `E_Q² ≤ 3^{s(l-l')} Ξ_l` for `Q ∈ 𝒲_{ι,l'}`, `ι ≤ l`. -/
theorem ofReal_homogErrorS_sq_le_countXi [NeZero d] {Cd : ℝ} (hCd : 100 ≤ Cd) (ν : ℝ)
    (σbar : ℤ → ℝ) (T : Finset ℤ) (ω : ℤ → ShellField d) (x : Vec d) {ι l l' : ℤ} (hι : ι ≤ l)
    {y : Vec d} (hy : y ∈ whitneyCentres Cd T x ι l') :
    ENNReal.ofReal (homogErrorS (1 / 256) 1 y l' (fun z ↦ coeffField ν (l' - 2) ω z)
        (σbar (l' - 2)) ^ 2) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (1 / 256 * ((l : ℝ) - l'))) * countXi Cd ν σbar T ω x l :=
  ofReal_homogErrorS_sq_le_countXiS (1 / 256) hCd ν σbar T ω x hι hy

end AnomalousScaling
