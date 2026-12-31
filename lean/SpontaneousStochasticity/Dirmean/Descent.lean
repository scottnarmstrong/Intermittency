module

public import SpontaneousStochasticity.Affine.OpenCubeExcess
public import SpontaneousStochasticity.Fixed.AffineSlopes
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Dirmean.Depth
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.IterationLemma
import Algsuperdiff.Section4.Provider.ExcessDecay.QuasiMonotone
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracyAttainment
import Mathlib.Data.Int.Interval

/-! # Finite affine descent on the good-depth interval -/

public section

namespace SpontaneousStochasticity.Dirmean

open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay

private theorem dirichlet_decay_sum {J M : ℤ} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) :
    (∑ j ∈ Finset.Icc J M, ρ ^ (j - J).toNat) ≤ (1 - ρ)⁻¹ := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map, ← tsum_geometric_of_lt_one hρ₀ hρ]
  have h (k : ℕ) :
      (((Nat.castEmbedding.trans (addLeftEmbedding J)) k : ℤ) - J).toNat = k := by
    change (J + (k : ℤ) - J).toNat = k
    omega
  simp only [h]
  exact (summable_geometric_of_lt_one hρ₀ hρ).sum_le_tsum _ (fun k _ => pow_nonneg hρ₀ k)

private theorem dirichlet_finite_excess_bound (b : ℕ) (hb : 0 < b) {J M : ℤ} (hJM : J ≤ M)
    {E p ε : ℤ → ℝ} {a ρ κ K : ℝ} (ha : 0 ≤ a) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hκ : 1 ≤ κ) (hK : 0 ≤ K) (hE : ∀ j, 0 ≤ E j) (hp : ∀ j, 0 ≤ p j)
    (hε : ∀ j, 0 ≤ ε j)
    (hmono : ∀ j, E j ≤ κ * E (j + 1))
    (hstab : ∀ j, |p j - p (j - 1)| ≤ K * (E j + E (j - 1)))
    (hstep : ∀ j, J ≤ j → j ≤ M → E (j - (b : ℤ)) ≤ E j / 2 + ε j * p j)
    (hdecay : ∀ j, J ≤ j → j ≤ M → ε j ≤ a * ρ ^ (j - J).toNat) :
    E J + p J ≤ (goodConst b κ K * badConst κ K) ^ 3 *
      Real.exp (goodRate K * (a / (1 - ρ))) * (E M + p M) := by
  let θ := (1 / 2 : ℝ) ^ ((b : ℝ)⁻¹)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθb : θ ^ b = 1 / 2 := by
    dsimp only [θ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb.ne'), Real.rpow_one]
  have hθlt : θ ^ b < 3 / 5 := by rw [hθb]; norm_num
  have hstep' (j : ℤ) (hj : J ≤ j) (hj' : j ≤ M) (_ : j ∉ (∅ : Finset ℤ)) :
      E (j - (b : ℤ)) ≤ θ ^ b * E j + ε j * p j + (fun _ : ℤ => (0 : ℝ)) j := by
    rw [hθb, add_zero, one_div, inv_mul_eq_div]
    exact hstep j hj hj'
  have hbound := combinedBound hθ hθlt hE hp hε (fun _ => le_rfl) hκ hK hmono hstab
    (n := J) (m := M) ∅ hstep' J le_rfl hJM
  simp only [Finset.empty_inter, Finset.card_empty, mul_zero, zero_add, Finset.sum_const_zero,
    add_zero] at hbound
  have hsum : (∑ j ∈ Finset.Icc J M, ε j) ≤ a / (1 - ρ) := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc J M, a * ρ ^ (j - J).toNat := by
        apply Finset.sum_le_sum
        intro j hj
        exact hdecay j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
      _ ≤ _ := by
        rw [← Finset.mul_sum, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (dirichlet_decay_sum hρ₀ hρ) ha
  have hK' := goodRate_nonneg hK
  have hC : 0 ≤ (goodConst b κ K * badConst κ K) ^ (3 : ℕ) :=
    pow_nonneg (mul_nonneg (zero_le_one.trans (one_le_goodConst b hκ hK))
      (zero_le_one.trans (one_le_badConst hκ hK))) _
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum hK')) hC)
    (add_nonneg (hE M) (hp M)))

private theorem dirichlet_concentric_subset {d : ℕ} (z : Vec d) {i j : ℤ} (hij : i ≤ j) :
    openCube z ((3 : ℝ) ^ i) ⊆ openCube z ((3 : ℝ) ^ j) := by
  intro x hx k hk
  have h := hx k hk
  have hside := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hij
  change z k - (3 : ℝ) ^ i / 2 < x k ∧ x k < z k + (3 : ℝ) ^ i / 2 at h
  change z k - (3 : ℝ) ^ j / 2 < x k ∧ x k < z k + (3 : ℝ) ^ j / 2
  constructor <;> linarith only [h.1, h.2, hside]

private theorem dirichlet_cube_volume {d : ℕ} (z : Vec d) (j : ℤ) :
    (volume (openCube z ((3 : ℝ) ^ j))).toReal = (3 : ℝ) ^ ((j : ℝ) * (d : ℝ)) := by
  rw [Classical.volume_openCube_side z (zpow_pos (by norm_num) _), ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]

private theorem dirichlet_excess_quasi {d : ℕ} (z : Vec d) (j : ℤ)
    (u : H1Function (openCube z ((3 : ℝ) ^ (j + 1)))) :
    affineExcessScaled j (openCube z ((3 : ℝ) ^ j)) u.toFun ≤
      (3 : ℝ) ^ (1 + (d : ℝ) / 2) *
        affineExcessScaled (j + 1) (openCube z ((3 : ℝ) ^ (j + 1))) u.toFun := by
  let U := openCube z ((3 : ℝ) ^ j)
  let W := openCube z ((3 : ℝ) ^ (j + 1))
  have hU : 0 < (volume U).toReal := by rw [dirichlet_cube_volume]; positivity
  have hW : 0 < (volume W).toReal := by rw [dirichlet_cube_volume]; positivity
  have hWm : MeasurableSet W := (Resolvent.killed_openCube_domain z _).isOpen.measurableSet
  have hWaxis : W = axisCube (fun i => z i - (3 : ℝ) ^ (j + 1) / 2) ((3 : ℝ) ^ (j + 1)) := by
    unfold W openCube axisCube
    congr 1
    funext i
    congr 1
    ring
  have hI (c : ℝ) (g : Vec d) : IntegrableOn (fun x => (u.toFun x - affineEval c g x) ^ 2) W :=
    (u.memL2.sub (memLp_affineEval_of_sandwich (zpow_pos (by norm_num) _) hWm hWaxis.le c g)).integrable_sq
  have h := affineExcessRaw_le_of_subset (dirichlet_concentric_subset z (by omega : j ≤ j + 1)) hW hU hI
  refine (mul_le_mul_of_nonneg_left h (zpow_pos (by norm_num) (-j)).le).trans_eq ?_
  have hratio : Real.sqrt ((volume W).toReal / (volume U).toReal) = (3 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [dirichlet_cube_volume, dirichlet_cube_volume, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 3),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  rw [hratio, affineExcessScaled, ← mul_assoc, ← mul_assoc]
  apply congrArg (· * affineExcessRaw W u.toFun)
  rw [← Real.rpow_intCast, ← Real.rpow_intCast,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  congr 1
  push_cast
  ring

/-- Descent from a top cube to any scale on a good-depth interval. The
local small-defect energy estimate also bounds the next smaller cube. -/
theorem exists_dirichlet_good_depth_descent (d : ℕ) [NeZero d] {α : ℝ} (hα : 0 < α) :
    ∃ ηaff C : ℝ, 0 < ηaff ∧ ηaff ≤ 1 ∧ 0 < C ∧
      ∀ (z : Vec d) (J M : ℤ), J ≤ M →
      let Q := fun j : ℤ => openCube z ((3 : ℝ) ^ j)
      ∀ (a : CoeffField d) (ν L σ : ℝ) (hν : 0 < ν) (hL : ν ≤ L), 0 < σ →
      ∀ (ha : ∀ j : ℤ, j ≤ M → IsEllipticFieldOn ν L (Q j) a),
      (∀ x ∈ Q M, symmPart (a x) = ν • (1 : Mat d)) →
      (∀ j : ℤ, J ≤ j → ∀ hj : j ≤ M,
        Affine.openCubeAffineDefect hν hL (ha j hj) σ ≤
          ηaff * (3 : ℝ) ^ (-α * ((j - J : ℤ) : ℝ))) →
      ∀ u : H1Function (Q M), IsDivFormWeakSolutionOn a (Q M) u 0 →
        let O := fun j => oscillationScaled j (Q j) u.toFun
        O J ≤ C * O M ∧ (ν / σ) * volumeAverage (Q (J - 1))
          (fun x => vecNormSq (u.grad x)) ≤ (C * O M) ^ 2 := by
  obtain ⟨A, hA, hlocal⟩ := Affine.exists_openCube_fixed_cutoff_affine_excess d
  obtain ⟨b, ηaff, hb, hηaff, hηaff₁, hpercent⟩ := exists_dirichlet_excess_threshold d hA
  let R := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (b : ℝ))
  have hR : 0 < R := by dsimp only [R]; positivity
  let ρ := (3 : ℝ) ^ (-α)
  have hρ₀ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  let κ := (3 : ℝ) ^ (1 + (d : ℝ) / 2)
  have hκ : 1 ≤ κ := Real.one_le_rpow (by norm_num) (by positivity)
  let K := 2 * Real.sqrt 3 * κ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let a₀ := A * R * ηaff
  have ha₀ : 0 ≤ a₀ := by dsimp only [a₀]; positivity
  let B := (goodConst b κ K * badConst κ K) ^ (3 : ℕ) *
    Real.exp (goodRate K * (a₀ / (1 - ρ)))
  have hB : 0 < B := mul_pos
    (pow_pos (mul_pos (zero_lt_one.trans_le (one_le_goodConst b hκ hK))
      (zero_lt_one.trans_le (one_le_badConst hκ hK))) _) (Real.exp_pos _)
  let L₀ := endpointConst d 1
  have hL₀ : 0 < L₀ := zero_lt_one.trans_le (one_le_endpointConst zero_lt_one)
  let C := (L₀ + Real.sqrt A) * B * L₀
  refine ⟨ηaff, C, hηaff, hηaff₁, by dsimp only [C]; positivity, ?_⟩
  intro z J M hJM Q a ν L σ hν hL hσ ha hsym hdef u hu O
  let v (j : ℤ) (hj : j ≤ M) : H1Function (Q j) :=
    u.restrict (Resolvent.killed_openCube_domain z _).isOpen (dirichlet_concentric_subset z hj)
  have hv (j : ℤ) (hj : j ≤ M) : IsDivFormWeakSolutionOn a (Q j) (v j hj) 0 :=
    isDivFormWeakSolutionOn_restrict (Resolvent.killed_openCube_domain z _).isOpen
      (dirichlet_concentric_subset z hj) hu
  let t (j : ℤ) := min j M
  have ht (j : ℤ) : t j ≤ M := min_le_right _ _
  have hmin (j : ℤ) : ∃ c g, IsAffineMinimizer (Q (t j)) u.toFun c g := by
    obtain ⟨c, g, hg, _⟩ := Affine.exists_affine_excess_minimizer z (t j) (v (t j) (ht j))
    exact ⟨c, g, hg⟩
  choose c g hg using hmin
  let E := fun j => affineExcessScaled (t j) (Q (t j)) u.toFun
  let p := fun j => slopeMagnitude (g j)
  let η (j : ℤ) := Affine.openCubeAffineDefect hν hL (ha (t j) (ht j)) σ
  have hη₀ (j : ℤ) : 0 ≤ η j := Affine.openCube_affine_defect_nonneg hν hL (ha (t j) (ht j)) hσ
  let ε := fun j => A * R * η j
  have hE (j : ℤ) : 0 ≤ E j :=
    mul_nonneg (zpow_pos (by norm_num) _).le (affineExcessRaw_nonneg _ _)
  have hp (j : ℤ) : 0 ≤ p j := slopeMagnitude_nonneg _
  have hε (j : ℤ) : 0 ≤ ε j := mul_nonneg (mul_nonneg hA.le hR.le) (hη₀ j)
  have hη' (j : ℤ) (hj : J ≤ j) (hj' : j ≤ M) : η j ≤ ηaff * ρ ^ (j - J).toNat := by
    have he : t j = j := min_eq_left hj'
    unfold η
    have h := hdef (t j) (by rwa [he]) (ht j)
    have hcast : ((t j - J : ℤ) : ℝ) = ((j - J).toNat : ℝ) := by
      rw [he, ← Int.cast_natCast]
      exact congrArg Int.cast (Int.toNat_of_nonneg (show 0 ≤ j - J by omega)).symm
    simpa only [hcast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_natCast, ρ] using h
  have hηsmall (j : ℤ) (hj : J ≤ j) (hj' : j ≤ M) : η j ≤ ηaff :=
    (hη' j hj hj').trans (mul_le_of_le_one_right hηaff.le (pow_le_one₀ hρ₀ hρ.le))
  have hmono (j : ℤ) : E j ≤ κ * E (j + 1) := by
    by_cases hj : j < M
    · have h₁ : t j = j := min_eq_left hj.le
      have h₂ : t (j + 1) = j + 1 := min_eq_left (by omega)
      dsimp only [E]
      rw [h₁, h₂]
      exact dirichlet_excess_quasi z j (v (j + 1) (by omega))
    · have hj' : M ≤ j := le_of_not_gt hj
      have he : t j = t (j + 1) := by dsimp only [t]; omega
      have heq : E j = E (j + 1) := by dsimp only [E]; rw [he]
      rw [heq]
      exact le_mul_of_one_le_left (hE (j + 1)) hκ
  have hstab (j : ℤ) : |p j - p (j - 1)| ≤ K * (E j + E (j - 1)) := by
    have hmem : MemLp u.toFun 2 (volumeMeasureOn (Q (t j))) := (v _ (ht j)).memL2
    have hfit1 := hg j
    have hfit2 := hg (j - 1)
    by_cases hj : j ≤ M
    · have h₁ : t j = j := min_eq_left hj
      have h₂ : t (j - 1) = j - 1 := min_eq_left (by omega)
      have hs := Fixed.fixed_affine_slope_comparison z j 1 (by norm_num)
        (by simpa only [h₁] using hmem) (by simpa only [h₁] using hfit1)
        (by simpa only [h₂] using hfit2)
      simpa only [E, p, K, κ, h₁, h₂, Int.cast_one, mul_one] using
        (abs_slopeMagnitude_sub_slopeMagnitude_le (g j) (g (j - 1))).trans hs
    · have h₁ : t j = M := min_eq_right (by omega)
      have h₂ : t (j - 1) = M := min_eq_right (by omega)
      have hs := Fixed.fixed_affine_slope_comparison z M 0 (by norm_num)
        (by simpa only [h₁] using hmem) (by simpa only [h₁] using hfit1)
        (by simpa only [h₂, sub_zero] using hfit2)
      have hKle : 2 * Real.sqrt 3 ≤ K := le_mul_of_one_le_right (by positivity) hκ
      have hsum : 0 ≤ E j + E (j - 1) := add_nonneg (hE _) (hE _)
      refine (abs_slopeMagnitude_sub_slopeMagnitude_le (g j) (g (j - 1))).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hKle hsum)
      simpa only [E, h₁, h₂, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, sub_zero] using hs
  have hlocal' (j : ℤ) (hj : J ≤ j) (hj' : j ≤ M) :
      E (j - (b : ℤ)) ≤ A * (3 : ℝ) ^ (-(b : ℤ)) * E j +
        A * R * η j * (E j + p j) ∧
      (ν / σ) * volumeAverage (Q (j - 1)) (fun x => vecNormSq (u.grad x)) ≤ A * (E j + p j) ^ 2 := by
    have he : t j = j := min_eq_left hj'
    have he' : t (j - (b : ℤ)) = j - (b : ℤ) := min_eq_left (by omega)
    have h := hlocal z (t j) a ν σ hν hσ hν hL (ha _ (ht j))
      (fun x hx => hsym x (dirichlet_concentric_subset z (ht j) hx))
      ((hηsmall j hj hj').trans hηaff₁) (v _ (ht j)) (hv _ (ht j))
      (c j) (g j) (hg j) (b : ℤ) (by omega)
    change affineExcessScaled (t j - (b : ℤ)) (Q (t j - (b : ℤ))) u.toFun ≤
      A * (3 : ℝ) ^ (-(b : ℤ)) * E j +
        A * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (((b : ℤ) : ℝ))) * η j * (E j + p j) ∧
      (ν / σ) * volumeAverage (Q (t j - 1)) (fun x => vecNormSq (u.grad x)) ≤ A * (E j + p j) ^ 2 at h
    rw [Int.cast_natCast] at h
    exact ⟨by simpa only [E, he, he'] using h.1, by simpa only [he] using h.2⟩
  have hstep (j : ℤ) (hj : J ≤ j) (hj' : j ≤ M) :
      E (j - (b : ℤ)) ≤ E j / 2 + ε j * p j := by
    have hcoef := mul_le_mul_of_nonneg_right (hpercent (η j) (hηsmall j hj hj')) (hE j)
    have h := (hlocal' j hj hj').1
    change E (j - (b : ℤ)) ≤ E j / 2 + (A * R * η j) * p j
    change (A * (3 : ℝ) ^ (-(b : ℤ)) + A * R * η j) * E j ≤ (1 / 2) * E j at hcoef
    linarith only [h, hcoef, mul_add (A * R * η j) (E j) (p j),
      add_mul (A * (3 : ℝ) ^ (-(b : ℤ))) (A * R * η j) (E j)]
  have hbound := dirichlet_finite_excess_bound b (by omega) hJM ha₀ hρ₀ hρ hκ hK hE hp hε hmono hstab hstep
    (fun j hj hj' => by
      change A * R * η j ≤ a₀ * ρ ^ (j - J).toNat
      rw [mul_assoc (A * R)]
      exact mul_le_mul_of_nonneg_left (hη' j hj hj') (mul_nonneg hA.le hR.le))
  have hend (j : ℤ) (hj : j ≤ M) : O j ≤ L₀ * (E j + p j) ∧ E j + p j ≤ L₀ * O j := by
    have he : t j = j := min_eq_left hj
    have hmem : MemLp u.toFun 2 (volumeMeasureOn (Q j)) := (v j hj).memL2
    have hh := Fixed.fixed_affine_corrector_endpoints z j hmem 0 (by simpa only [he] using hg j)
    simpa only [E, p, he, vecDot_zero_left, sub_zero] using hh
  have hsmall : E J + p J ≤ B * (L₀ * O M) :=
    hbound.trans (mul_le_mul_of_nonneg_left (hend M le_rfl).2 hB.le)
  have hOM : 0 ≤ O M := mul_nonneg (zpow_pos (by norm_num) _).le (normalizedL2On_nonneg _ _)
  have hm₁ : L₀ * (B * (L₀ * O M)) ≤ C * O M := by
    dsimp only [C]
    rw [add_mul, add_mul, add_mul]
    rw [show L₀ * (B * (L₀ * O M)) = (L₀ * B * L₀) * O M by ring]
    exact le_add_of_nonneg_right (by positivity)
  have hm₂ : Real.sqrt A * (B * (L₀ * O M)) ≤ C * O M := by
    dsimp only [C]
    rw [add_mul, add_mul, add_mul]
    rw [show Real.sqrt A * (B * (L₀ * O M)) = (Real.sqrt A * B * L₀) * O M by ring]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨(hend J hJM).1.trans ((mul_le_mul_of_nonneg_left hsmall hL₀.le).trans hm₁), ?_⟩
  have hD := (hlocal' J le_rfl hJM).2
  rw [← Real.sq_sqrt hA.le, ← mul_pow] at hD
  exact hD.trans (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (hE _) (hp _)))
    ((mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _)).trans hm₂) 2)

end SpontaneousStochasticity.Dirmean
