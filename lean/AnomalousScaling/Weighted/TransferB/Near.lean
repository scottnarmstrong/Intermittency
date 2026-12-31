module

public import AnomalousScaling.Weighted.TransferB.Dilution
public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Prelim.Defs.Response
import AnomalousScaling.Weighted.TransferB.Fields
import AnomalousScaling.Root.Near.Family
import AnomalousScaling.Prelim.HomogDet.Identities
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Prelim.Perturb.SmoothTransport

/-!
# One top cube, seen from a child

AZ `sections/08-weighted.tex:435-443`: for a family of fields on a top cube which, on the cubes
near the child `v`, differ from fields of canonical errors of `v` by constant skew matrices, the
weighted sum over the cube is bounded by the sum over the cubes far from `v` and the canonical
error of `v`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal NNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

private theorem transferB_sqrt_near {J1 J0 q ε : ℝ} (hJ1 : 0 ≤ J1) (hJ0 : 0 ≤ J0) (hε : 0 ≤ ε)
    {a e : ℝ} (ha2 : a ≤ Real.sqrt 2) (he : 0 ≤ e) (hee : e ≤ ε) (hq : q = J0)
    (h : Real.sqrt J1 ≤ a * (Real.sqrt J0 + e * Real.sqrt (1 + q))) :
    J1 ≤ 4 * (1 + ε) ^ 2 * J0 + 4 * ε ^ 2 := by
  subst hq
  set X := Real.sqrt q with hX
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hX2 : X ^ 2 = q := Real.sq_sqrt hJ0
  have h1 : Real.sqrt (1 + q) ≤ 1 + X := by
    rw [Real.sqrt_le_left (by linarith only [hX0])]
    linarith only [hX0, hX2, show (1 + X) ^ 2 = 1 + 2 * X + X ^ 2 by ring]
  have h2 : Real.sqrt J1 ≤ Real.sqrt 2 * ((1 + ε) * X + ε) := by
    refine h.trans (mul_le_mul ha2 ?_ (add_nonneg hX0 (mul_nonneg he (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _))
    have h3 := mul_le_mul hee h1 (Real.sqrt_nonneg _) hε
    linarith only [h3, show ε * (1 + X) = ε * X + ε by ring,
      show (1 + ε) * X = X + ε * X by ring]
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rw [Real.sq_sqrt hJ1, mul_pow, Real.sq_sqrt zero_le_two] at h4
  refine h4.trans ?_
  rw [← hX2]
  nlinarith only [sq_nonneg ((1 + ε) * X - ε)]

/-- The weights `(1 - 3^{-2s}) 3^{-2s(n+2)}` sum to at most one. -/
theorem tsum_transferWeight_add_two_le {s : ℝ} (hs : 0 < s) :
    ∑' n : ℕ, transferWeight s (n + 2) ≤ 1 := by
  refine (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 2) (transferWeight s)).trans ?_
  set q : ℝ := (3 : ℝ) ^ (-(2 * s)) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_three _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hs])
  have h : ∀ n : ℕ, transferWeight s n = ENNReal.ofReal ((1 - q) * q ^ n) := fun n ↦ by
    rw [transferWeight, hq, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul zero_le_three, neg_mul]
  have hsum : Summable fun n : ℕ ↦ (1 - q) * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  rw [tsum_congr h, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (sub_nonneg.2 hq1.le) (pow_nonneg hq0 n)) hsum, tsum_mul_left,
    tsum_geometric_of_lt_one hq0 hq1, mul_inv_cancel₀ (sub_pos.2 hq1).ne', ENNReal.ofReal_one]

/-- The canonical error of the plain flavor with the weights of the transfer. -/
theorem canonicalError_pl_eq (ν γ : ℝ) (σbar : ℤ → ℝ) (v : Window d) (cv : ℤ) {s : ℝ}
    (r : ℝ) (ω : ℤ → ShellField d) :
    canonicalError ν γ σbar v cv .pl s r ω =
      (∑' n : ℕ, transferWeight s (n + 2) *
        canonicalLevel ν γ σbar v cv .pl r (v.scale - 2 - n) ω) ^ (1 / 2 : ℝ) := by
  unfold canonicalError
  rw [← ENNReal.tsum_mul_left]
  refine congrArg (· ^ (1 / 2 : ℝ)) (tsum_congr fun n ↦ ?_)
  have htop : Flavor.pl.top v.scale = v.scale - 2 := rfl
  have hexp : v.scale - (v.scale - 2 - (n : ℤ)) = ((n + 2 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [htop, hexp, transferWeight, ← mul_assoc, mul_comm (1 - _),
    ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _),
    mul_comm (ENNReal.ofReal (_ ^ _)), Int.cast_natCast]

/-- **One top cube** (`08:435-443`). The fields `b κ` live on the cube `R(y + □_t)`; each of them
is, up to a constant skew matrix `H` with `|σ'/σ̄_{l_v} - 1| + σ̄_{l_v}^{-1}|H| ≤ ε`, the field of a
canonical error of `v` for a perturbation of radius `r'`. -/
theorem exists_transfer_top_cube (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (ν γ : ℝ) (σbar : ℤ → ℝ) (v : Window d) (cv : ℤ), 0 < ν →
      0 < σbar v.scale → ∀ (y : Vec d) (t : ℤ), v.scale ≤ t →
      (∃ z : Fin d → ℤ, y = (3 : ℝ) ^ (v.scale - 2) • fun i ↦ (z i : ℝ)) →
      ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → ∀ σ' : ℝ, 0 < σ' → σbar v.scale ≤ 2 * σ' →
      ∀ {ι : Type} (b : ι → CoeffField d),
      (∀ κ, IsUniformlyElliptic (rotCube (v.rot : Mat d) y t) (b κ)) →
      (∀ k ≤ t, ∀ Q ∈ triadicSubcubes (v.rot : Mat d) y t k,
        (⨆ κ, ENNReal.ofReal (coarseJ Q (b κ) σ')) ≠ ∞) →
      ∀ (r' ε : ℝ) (ω : ℤ → ShellField d), 0 ≤ ε →
      (∀ κ, ∃ K' ∈ v.perturbations γ r', ∃ H : Mat d, matTranspose H = -H ∧
        |σ' / σbar v.scale - 1| + (σbar v.scale)⁻¹ * matrixOperatorNorm H ≤ ε ∧
        b κ = fun z ↦ canonicalField ν v cv .pl ω z +
          (K' z - volumeAverageMat v.bigCube K') + H) →
      (∑' n : ℕ, transferWeight s n * ⨆ Q ∈ triadicSubcubes (v.rot : Mat d) y t (t - n),
          ⨆ κ, ENNReal.ofReal (coarseJ Q (b κ) σ')) ^ (1 / 2 : ℝ) ≤
        C * ((∑' n : ℕ, transferWeight s n *
              ⨆ Q ∈ triadicSubcubes (v.rot : Mat d) y t (t - n),
                ⨆ _ : Disjoint Q (v.nbhd (rho2 d)), ⨆ κ, ENNReal.ofReal (coarseJ Q (b κ) σ')) ^
                  (1 / 2 : ℝ) +
          ENNReal.ofReal ((3 : ℝ) ^ (-s * ((t : ℝ) - v.scale))) *
            (ENNReal.ofReal (1 + ε) * canonicalError ν γ σbar v cv .pl s r' ω +
              ENNReal.ofReal ε)) := by
  obtain ⟨C, hC, hdil⟩ := exists_transfer_dilution d hd
  refine ⟨2 * C, one_le_mul one_le_two hC, ?_⟩
  intro ν γ σbar v cv hν hσ y t ht hy s hs hs4 σ' hσ' hσσ ι b hb hfin r' ε ω hε hnear
  set S : Set (Vec d) → ℝ≥0∞ := fun Q ↦ ⨆ κ, ENNReal.ofReal (coarseJ Q (b κ) σ') with hS
  have hsub : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (x : Vec d) (j : ℤ),
      rotCube R x j ⊆ rotCube (v.rot : Mat d) y t →
      S (rotCube R x j) ≤ (∑ᶠ Q ∈ triadicSubcubes R x j (j - 1), S Q) / 3 ^ d := by
    intro R hR x j hxj
    have hf : (triadicSubcubes R x j (j - 1)).Finite :=
      finite_triadicSubcubes R x (sub_le_self _ zero_le_one)
    refine iSup_le fun κ ↦ ?_
    have h := coarseJ_rotCube_le_average hR (perturb_elliptic_restrict (hb κ) hxj) hσ' 1
    rw [Nat.cast_one, mul_one, finsum_mem_eq_finite_toFinset_sum _ hf] at h
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [finsum_mem_eq_finite_toFinset_sum _ hf,
      ENNReal.ofReal_div_of_pos (pow_pos three_pos _),
      ENNReal.ofReal_pow zero_le_three, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_sum_of_nonneg fun Q _ ↦ coarseJ_nonneg Q (b κ) σ']
    exact ENNReal.div_le_div_right (Finset.sum_le_sum fun Q _ ↦
      le_iSup (fun κ ↦ ENNReal.ofReal (coarseJ Q (b κ) σ')) κ) _
  set V : ℤ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (4 * (1 + ε) ^ 2) * canonicalLevel ν γ σbar v cv .pl r' k ω +
      ENNReal.ofReal (4 * ε ^ 2) with hV
  have hVle : ∀ k ≤ v.scale - 2, ∀ x ∈ v.family .pl k, S (rotCube (v.rot : Mat d) x k) ≤ V k := by
    intro k _ x hx
    refine iSup_le fun κ ↦ ?_
    obtain ⟨K', hK', H, hH, hHε, hbκ⟩ := hnear κ
    have hA := continuous_symm_canonicalField ν v cv .pl ω
    have hell := isUniformlyElliptic_add_perturbation hν v hK' hA.1 hA.2 v.rot.2
      (v.closure_rotCube_family_subset hx)
    have h := coarseJ_sqrt_add_constant_skew v.rot.2 hell hH hσ hσ'
    set a : CoeffField d := fun z ↦ canonicalField ν v cv .pl ω z +
      (K' z - volumeAverageMat v.bigCube K') with ha
    have hbκ' : b κ = fun z ↦ a z + H := hbκ
    set σ := σbar v.scale with hσdef
    have hratio : Real.sqrt σ / Real.sqrt σ' ≤ Real.sqrt 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hσ'), ← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt hσσ
    have he : 0 ≤ |σ' / σ - 1| + σ⁻¹ * matrixOperatorNorm H :=
      add_nonneg (abs_nonneg _) (mul_nonneg (inv_nonneg.2 hσ.le) (matrixOperatorNorm_nonneg _))
    have hJ := transferB_sqrt_near (coarseJ_nonneg _ _ _) (coarseJ_nonneg _ _ _) hε
      hratio he hHε rfl h
    rw [hbκ']
    refine (ENNReal.ofReal_le_ofReal hJ).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (coarseJ_nonneg _ _ _)) (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    refine add_le_add (mul_le_mul_right ?_ _) le_rfl
    exact le_iSup₂_of_le x hx (le_iSup₂ (f := fun K (_ : K ∈ v.perturbations γ r') ↦
      ENNReal.ofReal (coarseJ (rotCube (v.rot : Mat d) x k)
        (fun z ↦ canonicalField ν v cv .pl ω z + (K z - volumeAverageMat v.bigCube K)) σ))
      K' hK')
  have hmain := hdil v y t ht hy s hs hs4 S hfin hsub V hVle
  have hVsum : (∑' n : ℕ, transferWeight s (n + 2) * V (v.scale - 2 - n)) ^ (1 / 2 : ℝ) ≤
      2 * (ENNReal.ofReal (1 + ε) * canonicalError ν γ σbar v cv .pl s r' ω +
        ENNReal.ofReal ε) := by
    set Z := ∑' n : ℕ, transferWeight s (n + 2) *
      canonicalLevel ν γ σbar v cv .pl r' (v.scale - 2 - n) ω with hZ
    have h1 : ∑' n : ℕ, transferWeight s (n + 2) * V (v.scale - 2 - n) ≤
        ENNReal.ofReal (4 * (1 + ε) ^ 2) * Z + ENNReal.ofReal (4 * ε ^ 2) := by
      have e : ∀ n : ℕ, transferWeight s (n + 2) * V (v.scale - 2 - n) =
          ENNReal.ofReal (4 * (1 + ε) ^ 2) * (transferWeight s (n + 2) *
            canonicalLevel ν γ σbar v cv .pl r' (v.scale - 2 - n) ω) +
          ENNReal.ofReal (4 * ε ^ 2) * transferWeight s (n + 2) := fun n ↦ by
        simp only [hV]
        ring
      rw [tsum_congr e, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      exact add_le_add le_rfl (mul_le_of_le_one_right' (tsum_transferWeight_add_two_le hs))
    have hsq : ∀ c : ℝ, 0 ≤ c →
        ENNReal.ofReal (4 * c ^ 2) ^ (1 / 2 : ℝ) = 2 * ENNReal.ofReal c := fun c hc ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
        show 4 * c ^ 2 = (2 * c) ^ 2 by ring, Real.sqrt_sq (by positivity),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans
      ((ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq _ (by linarith only [hε]), hsq _ hε,
      canonicalError_pl_eq, ← hZ]
    ring
  refine hmain.trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_comm (2 : ℝ≥0∞), mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left' one_le_two) ?_
  refine (mul_le_mul_right hVsum _).trans_eq ?_
  ring

end AnomalousScaling.Weighted
