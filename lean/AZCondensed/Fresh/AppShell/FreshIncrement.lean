module

public import AZCondensed.Fresh.AppShell.Increment
public import AZCondensed.Defs.Interface.FreshTensorAt
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Fresh.AppShell.NormMoment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Fresh-field increments from the shell expansion and the geometric scale sum. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Form
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed

private theorem fresh_shell_index_sum {L : ℤ} (g : ℕ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Ioc L (L + (g : ℤ)), f k =
      ∑ j ∈ Finset.Icc 1 g, f (L + (j : ℤ)) := by
  let E : ℕ ↪ ℤ := ⟨fun j ↦ L + (j : ℤ), fun a b h ↦ by
    change L + (a : ℤ) = L + (b : ℤ) at h
    omega⟩
  have he : Finset.Ioc L (L + (g : ℤ)) = (Finset.Icc 1 g).map E := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_Icc]
    change (L < k ∧ k ≤ L + (g : ℤ)) ↔ ∃ j : ℕ, (1 ≤ j ∧ j ≤ g) ∧ L + (j : ℤ) = k
    constructor
    · rintro ⟨hL, hk⟩
      have hn : 0 ≤ k - L := sub_nonneg.2 hL.le
      have h := Int.toNat_of_nonneg hn
      exact ⟨(k - L).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, ⟨h1, hj⟩, rfl⟩
      constructor <;> omega
  rw [he, Finset.sum_map]
  rfl

private theorem fresh_decay_sum_le (γ : ℝ) (hγ : γ ≤ 1 / 4) (g : ℕ) :
    ∑ j ∈ Finset.Icc 1 g, (3 : ℝ) ^ (-(1 - γ) * (j : ℝ)) ≤
      (1 - (3 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹ := by
  let r := (3 : ℝ) ^ (-(3 / 4 : ℝ))
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 g, r ^ j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg j))
    _ ≤ ∑' j : ℕ, r ^ j := (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun j _ ↦ pow_nonneg hr0 j)
    _ = _ := tsum_geometric_of_lt_one hr0 hr1

variable {d : ℕ} [NeZero d]

/-- Equation (4.21). The fresh-field increment has the claimed short-distance moment bound,
conditional on the finite-shell representation. -/
theorem eLpNorm_fresh_tensor_sub_le_of_inputs
    (fresh_tensor_eq_sum_one_shell_tensor :
      ∀ (M : ABKModel d) (z : Vec d) (m : ℤ) (g : ℕ) (ω : ℤ → ShellField d),
      (freshTensor M z m g ω =ᵐ[volume.restrict (cube z m)]
        (fun x ↦ (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensor z m (ω k) x)) ∧
      Continuous (freshTensorAt M z m g ω) ∧
      (∀ᵐ x ∂volume.restrict (cube z m),
        ∀ hx : x ∈ cube z m, freshTensorAt M z m g ω ⟨x, hx⟩ = freshTensor M z m g ω x) ∧
      (∀ x : cube z m, freshTensorAt M z m g ω x =
        (sigmaBar M (m - g))⁻¹ •
          ∑ k ∈ Finset.Ioc (m - (g : ℤ)) m, oneShellTensorAt z m (ω k) x))
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (x y : cube z m),
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y.1 - a)) →
    Book.Ch02.vecNorm (x.1 - y.1) ≤ Real.sqrt d * (3 : ℝ) ^ (m - (g : ℤ)) →
    ∀ q : ℝ, 1 ≤ q →
    let B := C * Real.sqrt (q * γ) *
      ∑ j ∈ Finset.Icc 1 g, (3 : ℝ) ^ (-(1 - γ) * (j : ℝ))
    AEStronglyMeasurable (fun ω ↦ freshTensorAt M z m g ω x - freshTensorAt M z m g ω y) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm
        (freshTensorAt M z m g ω x - freshTensorAt M z m g ω y))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ) := by
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨1, 1, 1 / 4, one_pos, one_pos, by norm_num, le_rfl,
      fun γ hγ hγ₀ M _ ↦ (hd M.shellPrefix.dimension).elim⟩
  obtain ⟨_, _, hσ⟩ := sigmaBar_approximation d hd
  obtain ⟨_, γ₀, _, hγ₀, hγ₀4, hσ⟩ := hσ cstar hcstar.1 hcstar.2
  obtain ⟨A, hA, hinc⟩ := eLpNorm_one_shell_tensor_sub_le (d := d)
  let N := (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ))
  have hN : 0 < N := mul_pos (by norm_num) (Real.rpow_pos_of_pos hcstar.1 _)
  let C := A * Real.sqrt d * N
  have hC : 0 < C := by dsimp [C]; positivity
  let R := (1 - (3 : ℝ) ^ (-(3 / 4 : ℝ)))⁻¹
  have hR : 0 < R := inv_pos.2 (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
  refine ⟨C, C * R, γ₀, hC, mul_pos hC hR, hγ₀, hγ₀4, ?_⟩
  intro γ hγ hγ₀ M hM hrot z m g x y hx hy hdxy q hq B
  let L : ℤ := m - g
  let S := Finset.Ioc L m
  let D := vecNorm (x.1 - y.1)
  have hD : 0 ≤ D := vecNorm_nonneg _
  let σ := (sigmaBar M L)⁻¹
  have hσ₀ : 0 < σ := inv_pos.2 (Annealed.sigmaBar_characterization M L).1
  let μ := M.P.toMeasure
  let p := ENNReal.ofReal q
  let X (k : ℤ) (w : ℤ → ShellField d) := oneShellTensorAt z m (w k) x - oneShellTensorAt z m (w k) y
  let T (w : ℤ → ShellField d) := freshTensorAt M z m g w x - freshTensorAt M z m g w y
  have he (w : ℤ → ShellField d) : T w = σ • ∑ k ∈ S, X k w := by
    change freshTensorAt M z m g w x - freshTensorAt M z m g w y = _
    rw [(fresh_tensor_eq_sum_one_shell_tensor M z m g w).2.2.2 x,
      (fresh_tensor_eq_sum_one_shell_tensor M z m g w).2.2.2 y, ← smul_sub, ← Finset.sum_sub_distrib]
  have hX (k : ℤ) (hk : k ∈ S) := hinc γ cstar M hM hrot z m k (Finset.mem_Ioc.1 hk).2 x y hx hy q hq
  have hS : AEStronglyMeasurable (fun w : ℤ → ShellField d ↦ ∑ k ∈ S, X k w) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ (hX k hk).1
  refine ⟨?_, ?_, ?_⟩
  · change AEStronglyMeasurable T μ
    exact (funext he).symm ▸ hS.const_smul σ
  · change eLpNorm (fun w ↦ matrixOperatorNorm (T w)) p μ ≤ ENNReal.ofReal B
    simp_rw [he, shell_matrix_operator_smul, abs_of_pos hσ₀]
    let Y (k : ℤ) (w : ℤ → ShellField d) := matrixOperatorNorm (X k w)
    let A₀ (w : ℤ → ShellField d) := matrixOperatorNorm (∑ k ∈ S, X k w)
    change eLpNorm (σ • A₀) p μ ≤ _
    have hp : 1 ≤ p := by simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
    have hb (k : ℤ) (hk : k ∈ S) : eLpNorm (Y k) p μ ≤
        ENNReal.ofReal (A * Real.sqrt q * (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (-k) * D) := (hX k hk).2
    have hAm : AEStronglyMeasurable A₀ μ := ShellField.continuous_matrixOperatorNorm.comp_aestronglyMeasurable hS
    have hAl (w : ℤ → ShellField d) : ‖A₀ w‖ ≤ (∑ k ∈ S, Y k) w := by
      rw [show A₀ w = _ from rfl, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
      simpa only [matrixOperatorNorm, Y, Finset.sum_apply, map_sum] using
        norm_sum_le S (fun k ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (X k w))
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg hσ₀.le]
    refine (mul_le_mul_right (((eLpNorm_mono_real hAm hAl).trans (eLpNorm_sum_le hp)).trans
      (Finset.sum_le_sum hb)) _).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity), ← ENNReal.ofReal_mul hσ₀.le]
    apply ENNReal.ofReal_le_ofReal
    have hσL : σ * (3 : ℝ) ^ (γ * (L : ℝ)) ≤ N * Real.sqrt γ := (hσ γ hγ hγ₀ M hM hrot L).2.2
    have hgeom (j : ℕ) : (3 : ℝ) ^ (γ * ((L : ℝ) + (j : ℝ))) * (3 : ℝ) ^ (-(L + (j : ℤ))) * (3 : ℝ) ^ L =
        (3 : ℝ) ^ (γ * (L : ℝ)) * (3 : ℝ) ^ (-(1 - γ) * (j : ℝ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1
      push_cast
      ring
    have hidx : S = Finset.Ioc L (L + (g : ℤ)) := by
      dsimp [S, L]
      congr 1
      omega
    rw [hidx, fresh_shell_index_sum]
    simp only [Int.cast_add, Int.cast_natCast]
    calc
      _ ≤ σ * ∑ j ∈ Finset.Icc 1 g,
          A * Real.sqrt q * (3 : ℝ) ^ (γ * ((L : ℝ) + (j : ℝ))) * (3 : ℝ) ^ (-(L + (j : ℤ))) *
            (Real.sqrt d * (3 : ℝ) ^ L) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left hdxy (by positivity)) hσ₀.le
      _ = (σ * (3 : ℝ) ^ (γ * (L : ℝ))) *
          (A * Real.sqrt q * Real.sqrt d * ∑ j ∈ Finset.Icc 1 g, (3 : ℝ) ^ (-(1 - γ) * (j : ℝ))) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc
          _ = σ * (A * Real.sqrt q * Real.sqrt d) *
              ((3 : ℝ) ^ (γ * ((L : ℝ) + (j : ℝ))) * (3 : ℝ) ^ (-(L + (j : ℤ))) * (3 : ℝ) ^ L) := by ring
          _ = _ := by rw [hgeom]; ring
      _ ≤ (N * Real.sqrt γ) *
          (A * Real.sqrt q * Real.sqrt d * ∑ j ∈ Finset.Icc 1 g, (3 : ℝ) ^ (-(1 - γ) * (j : ℝ))) :=
        mul_le_mul_of_nonneg_right hσL (by positivity)
      _ = B := by
        dsimp only [B, C]
        rw [Real.sqrt_mul (zero_le_one.trans hq)]
        ring
  · exact (mul_le_mul_of_nonneg_left (fresh_decay_sum_le γ (hγ₀.trans hγ₀4) g)
      (mul_nonneg hC.le (Real.sqrt_nonneg _))).trans_eq (by ring)

end AZCondensed
