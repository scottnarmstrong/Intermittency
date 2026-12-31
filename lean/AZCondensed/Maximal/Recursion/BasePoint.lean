module

public import AZCondensed.Frozen.Defs.maximalAverage
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Defs.Interface.ObservationAverage
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section4.Provider.Annular.LatticeCover

/-! # Crude bound for the normalized observation supremum -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed

variable {d : ℕ}

/-- The closed interior neighborhood `K_y` (Lemma 3.5). -/
def observationNeighborhood (y : Vec d) (n : ℤ) : Set (Vec d) :=
  {x | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}

private theorem restriction_neighborhood_subset {n j : ℤ} {y x : Vec d}
    (hn : n + 2 ≤ j) (hx : x ∈ cube y (j - 2)) :
    observationNeighborhood x n ⊆ cube y (j - 1) := by
  intro w hw
  rw [Prelim.mem_cube_iff_coord] at hx ⊢
  intro l
  have hn' : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (j - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have he : (3 : ℝ) ^ (j - 1) = 3 * (3 : ℝ) ^ (j - 2) := by
    rw [show j - 1 = 1 + (j - 2) by omega, zpow_add₀ (by norm_num), zpow_one]
  calc
    |w l - y l| = |(w l - x l) + (x l - y l)| := by congr 1; ring
    _ ≤ |w l - x l| + |x l - y l| := abs_add_le _ _
    _ < _ := by
      rw [he]
      have hwl : |w l - x l| ≤ 5 * (3 : ℝ) ^ n / 6 := hw l
      linarith [hx l, hwl, hn', show 0 < (3 : ℝ) ^ (j - 2) by positivity]

private theorem restriction_neighborhood_dist {n : ℤ} {x w w' : Vec d}
    (hw : w ∈ observationNeighborhood x n) (hw' : w' ∈ observationNeighborhood x n) :
    ‖w - w'‖ ≤ (3 : ℝ) ^ (n + 1) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  change |w k - w' k| ≤ _
  rw [zpow_add₀ (by norm_num), zpow_one]
  have h₁ : |w k - x k| ≤ _ := hw k
  have h₂ : |w' k - x k| ≤ _ := hw' k
  have h := abs_add_le (w k - x k) (-(w' k - x k))
  rw [abs_neg, show w k - x k + -(w' k - x k) = w k - w' k by ring] at h
  linarith [show 0 ≤ (3 : ℝ) ^ n by positivity]

private theorem restriction_oscillation_le {α : Type*} {K : Set α} (hK : K.Nonempty)
    {f : α → ℝ} {S : ℝ} (h : ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ S) :
    sSup (f '' K) - sInf (f '' K) ≤ S := by
  obtain ⟨x₀, hx₀⟩ := hK
  have hn : (f '' K).Nonempty := ⟨f x₀, x₀, hx₀, rfl⟩
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  refine le_csInf hn ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [sub_le_iff_le_add]
  apply csSup_le hn
  rintro _ ⟨x, hx, rfl⟩
  linarith [(abs_le.mp (h x hx y hy)).2]

private theorem restriction_cellIndex_finite {n k : ℤ} (h : n ≤ k) :
    (cellIndex d n k).Finite := by
  have he : cellIndex d n k = (latticeCubeFinset d n k : Set (Fin d → ℤ)) := by
    ext x
    exact (mem_latticeCubeFinset_iff h x).symm
  rw [he]
  exact Finset.finite_toSet _

private theorem restriction_average_rpow_le {n k : ℤ} (hn : n ≤ k)
    (y : Vec d) (f : Vec d → ℝ) {p : ℝ} (hp : 0 < p) :
    (ENNReal.ofReal (latticeAverage y n k (fun x ↦ |f x| ^ p))) ^ (1 / p) ≤
      ⨆ b : {b // b ∈ cellIndex d n k},
        ENNReal.ofReal |f (y + (3 : ℝ) ^ n • fun l ↦ (b.1 l : ℝ))| := by
  classical
  let S := (restriction_cellIndex_finite (d := d) hn).toFinset
  let F := fun b : Fin d → ℤ ↦ |f (y + (3 : ℝ) ^ n • fun l ↦ (b l : ℝ))|
  have hc : 0 < S.card := by
    change 0 < (restriction_cellIndex_finite (d := d) hn).toFinset.card
    rw [← Set.ncard_eq_toFinset_card _ (restriction_cellIndex_finite (d := d) hn),
      Prelim.ncard_cellIndex hn]
    positivity
  let T := S.sup' (Finset.card_pos.mp hc) F
  obtain ⟨b, hb, hTb⟩ := Finset.exists_mem_eq_sup' (Finset.card_pos.mp hc) F
  have he : T = F b := hTb
  have hT : 0 ≤ T := by rw [he]; exact abs_nonneg _
  have hle : latticeAverage y n k (fun x ↦ |f x| ^ p) ≤ T ^ p := by
    rw [latticeAverage, finsum_mem_eq_finite_toFinset_sum _
      (restriction_cellIndex_finite (d := d) hn), Set.ncard_eq_toFinset_card _
        (restriction_cellIndex_finite (d := d) hn)]
    change (∑ b ∈ S, F b ^ p) / (S.card : ℝ) ≤ T ^ p
    rw [div_le_iff₀ (by exact_mod_cast hc), mul_comm]
    calc
      _ ≤ ∑ _b ∈ S, T ^ p := Finset.sum_le_sum fun b hb ↦
        Real.rpow_le_rpow (abs_nonneg _) (Finset.le_sup' F hb) hp.le
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (ENNReal.ofReal (T ^ p)) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by positivity)
    _ = ENNReal.ofReal T := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hT hp.le, one_div, ENNReal.rpow_rpow_inv hp.ne']
    _ ≤ _ := by
      rw [he]
      exact le_iSup_of_le ⟨b, by simpa only [S, Set.Finite.mem_toFinset] using hb⟩ le_rfl


private theorem restriction_observationAverage_self (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (x : Vec d) (u : Vec d → ℝ) (du : Vec d → Vec d) :
    observationAverage n e' obs p x (n + 2) u du = |observationValue n e' obs x u du| ^ p := by
  have hS : cellIndex d n n = {0} := by
    have hc : (cellIndex d n n).ncard = 1 := by rw [Prelim.ncard_cellIndex le_rfl]; simp
    rw [Set.ncard_eq_one] at hc
    obtain ⟨b, he⟩ := hc
    have hb : (0 : Fin d → ℤ) ∈ cellIndex d n n := by
      refine (mem_latticeCubeFinset_iff le_rfl _).1 ?_
      exact (mem_latticeCubeFinset_iff le_rfl _).2 (zero_mem_latticeCubeSet n n)
    rw [he, Set.mem_singleton_iff] at hb
    simpa only [← hb] using he
  rw [observationAverage, show n + 2 - 2 = n by omega, latticeAverage, hS]
  have hz : (fun _ : Fin d ↦ (0 : ℝ)) = (0 : Vec d) := rfl
  simp [hz]

/-- Equation (6.19) (cellwise). The single-cell observation is bounded by the parent regularity
estimate before the spatial average and normalized supremum are taken. -/
theorem restriction_cellwise_observation_le_of_inputs [NeZero d]
    (observation_le_oscillation :
        ∃ C : ℝ, 0 < C ∧
        ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
        (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
        (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
        y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
        ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
        υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
        let K := observationNeighborhood y n
        let yυ := y + (3 : ℝ) ^ n • υ
        max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
          C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K)))
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C ≥ C₀, ∀ {γ : ℝ}, 0 < γ → ∀ {j n : ℤ}, n + 2 ≤ j →
      ∀ {y x e' : Vec d},
      (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ (j - 2) • fun l ↦ (k l : ℝ)) →
      (∃ k : Fin d → ℤ, x = (3 : ℝ) ^ n • fun l ↦ (k l : ℝ)) →
      x ∈ cube y (j - 2) → Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ (u : H1Function (cube y j)) (D : ℝ) (p : ℝ), 1 ≤ D → 0 < p →
      let uCont := shrinkingAverageLimit u.toFun
      ContinuousOn uCont (cube y j) → uCont =ᵐ[volume.restrict (cube y j)] u.toFun →
      (∀ w ∈ cube y (j - 1), ∀ w' ∈ cube y (j - 1), ∀ l : ℤ, l ≤ j - 1 →
        ‖w - w'‖ ≤ (3 : ℝ) ^ l →
        (3 : ℝ) ^ (-(l : ℝ) / 2) * |uCont w - uCont w'| ≤
          C₀ * ‖w - w'‖ ^ (1 / 2 : ℝ) *
            (3 : ℝ) ^ (C₀ * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - l)) * D) →
      (ENNReal.ofReal (observationAverage n e' obs p x (n + 2) uCont u.grad)) ^ (1 / p) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - n))) *
          ENNReal.ofReal D := by
  obtain ⟨C₁, hC₁, hobs⟩ := observation_le_oscillation
  let C := C₀ + 3 * C₀ * C₁
  have hC : C₀ ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hC, ?_⟩
  intro γ hγ j n hn y x e' hy hx hx' he obs u D p hD hp
  dsimp only
  intro hcont hae hpoint
  let v : H1Function (cube y j) :=
    ⟨shrinkingAverageLimit u.toFun, u.grad, u.memL2.ae_eq hae.symm, u.gradMemL2, by
      intro l φ hφ hc hs
      rw [← u.hasWeakGradient l φ hφ hc hs]
      exact integral_congr_ae (hae.mono fun w hw ↦ congrArg (· * _) hw)⟩
  have hsub := restriction_neighborhood_subset hn hx'
  let a := (3 : ℝ) ^ ((n + 1 : ℤ) : ℝ)
  let B := (3 : ℝ) ^ (C₀ * Real.sqrt γ * ((j : ℝ) - n))
  have ha : 0 < a := by dsimp [a]; positivity
  have hscale : a = (3 : ℝ) ^ (n + 1) := Real.rpow_intCast _ _
  have hosc : sSup (v.toFun '' observationNeighborhood x n) -
      sInf (v.toFun '' observationNeighborhood x n) ≤ C₀ * a * B * D := by
    apply restriction_oscillation_le
    · exact ⟨x, fun l ↦ by simp only [sub_self, abs_zero]; positivity⟩
    · intro w hw w' hw'
      have hl := hpoint w (hsub hw) w' (hsub hw') (n + 1) (by omega) (restriction_neighborhood_dist hw hw')
      have hgap : (((j - 1 : ℤ) : ℝ) - ((n + 1 : ℤ) : ℝ)) ≤ (j : ℝ) - n := by push_cast; linarith
      have hdd : ‖w - w'‖ ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (hscale.symm ▸ restriction_neighborhood_dist hw hw') (by norm_num)
      have hpow : (3 : ℝ) ^ (C₀ * Real.sqrt γ * (((j - 1 : ℤ) : ℝ) - ((n + 1 : ℤ) : ℝ))) ≤ B :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hgap (by positivity))
      have hh : (3 : ℝ) ^ (-((n + 1 : ℤ) : ℝ) / 2) * |v w - v w'| ≤
          C₀ * a ^ (1 / 2 : ℝ) * B * D :=
        hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hdd hC₀.le) hpow (by positivity) (by positivity)) (by linarith))
      have he : (3 : ℝ) ^ (-((n + 1 : ℤ) : ℝ) / 2) = (a ^ (1 / 2 : ℝ))⁻¹ := by
        dsimp only [a]
        rw [← Real.rpow_mul (by norm_num : 0 ≤ (3 : ℝ)),
          ← Real.rpow_neg (by norm_num : 0 ≤ (3 : ℝ))]
        congr 1
        ring
      rw [he, ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at hh
      have hh' : |v w - v w'| ≤ C₀ * a ^ (1 / 2 : ℝ) * B * D * a ^ (1 / 2 : ℝ) := hh
      convert hh' using 1
      rw [show C₀ * a ^ (1 / 2 : ℝ) * B * D * a ^ (1 / 2 : ℝ) =
          C₀ * (a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ)) * B * D by ring,
        ← Real.rpow_add ha, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hval : |observationValue n e' obs x v.toFun v.grad| ≤
      C₁ * (3 : ℝ) ^ (-n) * (sSup (v.toFun '' observationNeighborhood x n) -
        sInf (v.toFun '' observationNeighborhood x n)) := by
    cases obs with
    | none =>
      have hr : (3 : ℝ) ^ (n - 2) < (3 : ℝ) ^ (n - 1) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      have hzero : (0 : Vec d) ∈ cube 0 0 := by
        rw [Prelim.mem_cube_iff_coord]
        intro l
        simp
      exact (le_max_left ..).trans (hobs n j y x e' hn hy hx hx' he
        ((3 : ℝ) ^ (n - 1)) 0 hr le_rfl hzero v hcont)
    | some rv =>
      have h := (le_max_right ..).trans (hobs n j y x e' hn hy hx hx' he
        rv.1.1 rv.1.2 rv.2.1 rv.2.2.1 rv.2.2.2 v hcont)
      simpa only [observationValue, abs_div, abs_of_pos
        ((show 0 < (3 : ℝ) ^ (n - 2) by positivity).trans rv.2.1)] using h
  have hfinal : |observationValue n e' obs x v.toFun v.grad| ≤
      C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - n)) * D := by
    calc
      _ ≤ C₁ * (3 : ℝ) ^ (-n) * (C₀ * a * B * D) :=
        hval.trans (mul_le_mul_of_nonneg_left hosc (by positivity))
      _ = (3 * C₀ * C₁) * B * D := by
        rw [hscale, zpow_add₀ (by norm_num), zpow_one]
        calc
          _ = ((3 : ℝ) ^ (-n) * (3 : ℝ) ^ n) * (3 * C₀ * C₁) * B * D := by ring
          _ = _ := by rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul]
      _ ≤ _ := by
        have hCn : 3 * C₀ * C₁ ≤ C := le_add_of_nonneg_left hC₀.le
        have hgap : 0 ≤ (j : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast (show n ≤ j by omega))
        dsimp only [B]
        gcongr; norm_num
  rw [restriction_observationAverage_self, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
    one_div, ENNReal.rpow_rpow_inv hp.ne', ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfinal


/-- Equation (6.19). The normalized supremum is bounded by the supremum of the finest observations
and by the parent regularity witness. -/
theorem exists_maximal_base_bound_of_inputs (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (localized_regularity : (d : ℕ) → 2 ≤ d → ∀ cstar : ℝ,
      (0 < cstar ∧ cstar ≤ 3 / 2) →
        ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (z : Vec d) (K : ℤ),
        let W := cube z (K + 1)
        ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
          Measurable D ∧
          (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
          ∀ᵐ ω ∂M.P.toMeasure.completion,
            1 ≤ D ω ∧
            ∀ L : ℤ, K ≤ L →
            ∀ (u : H1Function W) (g : VectorL2 W),
              IsNormalizedPair M (K + 1) W (coeffField M.nu L ω) u g →
              let uCont := shrinkingAverageLimit u.toFun
              ContinuousOn uCont W ∧ uCont =ᵐ[volume.restrict W] u.toFun ∧
              ∀ x ∈ cube z K, ∀ y ∈ cube z K, ∀ i : ℤ, i ≤ K →
                oscillationScaled i (cube x i) u.toFun ≤
                  C * (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω ∧
                (‖x - y‖ ≤ (3 : ℝ) ^ i →
                  (3 : ℝ) ^ (-(i : ℝ) / 2) * |uCont x - uCont y| ≤
                    C * ‖x - y‖ ^ (1 / 2 : ℝ) *
                      (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω))
    (observation_le_oscillation :
        ∃ C : ℝ, 0 < C ∧
        ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
        (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
        (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
        y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
        ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
        υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
        let K := observationNeighborhood y n
        let yυ := y + (3 : ℝ) ^ n • υ
        max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
          C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (j : ℤ) (a : Fin d → ℤ),
      let z : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (a l : ℝ)
      let W := cube z j
      ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
        Measurable D ∧
        (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ))
          ∂M.P.toMeasure.completion) ≤ 2 ∧
        ∀ᵐ ω ∂M.P.toMeasure.completion,
          1 ≤ D ω ∧
          ∀ (n : ℤ), n + 2 ≤ j →
          ∀ (p : ℝ), 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) →
          ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
          let B := ⨆ (u : H1Function W) (g : VectorL2 W)
              (_ : IsNormalizedPair M j W (coeffField M.nu j ω) u g),
              ⨆ x : {x // x ∈ cellIndex d n (j - 2)},
                (ENNReal.ofReal (observationAverage n e' obs p
                  (z + (3 : ℝ) ^ n • fun l ↦ (x.1 l : ℝ)) (n + 2)
                  (shrinkingAverageLimit u) u.grad)) ^ (1 / p)
          maximalAverage M n e' obs p j a ω ≤ B ∧
            B ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (C * Real.sqrt γ * ((j : ℝ) - n))) *
              ENNReal.ofReal (D ω) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, γ₀, hC₀, hγ₀, hγ₀', hloc⟩ := localized_regularity d hd cstar hcstar
  obtain ⟨C, hC, hcell⟩ := restriction_cellwise_observation_le_of_inputs
    observation_le_oscillation C₀ hC₀
  refine ⟨C, γ₀, hC₀.trans_le hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax M hM hR j a
  dsimp only
  obtain ⟨K, rfl⟩ : ∃ K : ℤ, j = K + 1 := ⟨j - 1, by omega⟩
  let j := K + 1
  let y : Vec d := (3 : ℝ) ^ (j - 2) • fun l ↦ (a l : ℝ)
  obtain ⟨D, hm, hmoment, hD⟩ := hloc γ hγ hγmax M hM hR y K
  have heq : j - 1 = K := by dsimp [j]; omega
  refine ⟨D, hm, ?_, ?_⟩
  · refine (lintegral_mono_ae ?_).trans hmoment
    filter_upwards [hD] with ω hω
    apply ENNReal.rpow_le_rpow_of_exponent_le
    · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hω.1
    · exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
  · filter_upwards [hD] with ω hω
    refine ⟨hω.1, ?_⟩
    intro n hn p hp _ e' he' obs
    refine ⟨?_, ?_⟩
    · unfold maximalAverage
      refine iSup_le fun u ↦ iSup_le fun g ↦ iSup_le fun hu ↦ ?_
      refine (restriction_average_rpow_le (by omega : n ≤ j - 2) y
        (fun x ↦ observationValue n e' obs x (shrinkingAverageLimit u) u.grad)
        (by linarith)).trans ?_
      apply iSup_le
      intro b
      refine le_iSup_of_le u (le_iSup_of_le g (le_iSup_of_le hu (le_iSup_of_le b ?_)))
      rw [restriction_observationAverage_self, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith),
        one_div, ENNReal.rpow_rpow_inv (by linarith : p ≠ 0)]
    · refine iSup_le fun u ↦ iSup_le fun g ↦ iSup_le fun hu ↦ iSup_le fun b ↦ ?_
      let x : Vec d := y + (3 : ℝ) ^ n • fun l ↦ (b.1 l : ℝ)
      have hx : x ∈ cube y (j - 2) := ⟨_, b.2, rfl⟩
      have hgrid : ∃ k : Fin d → ℤ, x = (3 : ℝ) ^ n • fun l ↦ (k l : ℝ) := by
        have hmem : x ∈ Set.range (fun b ↦ triadicLatticePoint (j - 2) a +
            triadicLatticePoint n b) := ⟨b.1, rfl⟩
        rw [Prelim.range_latticePoint_add_eq (by omega : n ≤ j - 2) a] at hmem
        obtain ⟨k, hk⟩ := hmem
        exact ⟨k, hk.symm⟩
      obtain ⟨hcont, hae, hpoint⟩ := hω.2 j (by omega) u g hu
      exact hcell hγ hn ⟨a, rfl⟩ hgrid hx he' obs u (D ω) p hω.1 (by linarith)
        hcont hae (fun w hw w' hw' l hl ht ↦ by
          have hwK : w ∈ cube y K := heq ▸ hw
          have hwK' : w' ∈ cube y K := heq ▸ hw'
          have hlK : l ≤ K := heq ▸ hl
          exact heq.symm ▸ (hpoint w hwK w' hwK' l hlK).2 ht)

end AZCondensed
