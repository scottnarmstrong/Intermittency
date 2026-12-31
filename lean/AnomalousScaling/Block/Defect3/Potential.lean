module

public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.Block.Potential.Estimate
import AnomalousScaling.Block.Defect12.Setup
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Block.Defect3.ShellAverage
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.TwoLevel.ChainB.Geometry
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# The fresh potential moment

The shell suprema and the spatial quadratic means in AZ (e.blk.potential)
are controlled before summing over the fresh scales.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Block

private theorem blk_potential_rms_moment {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {F : ι → Ω → ℝ} (hFm : ∀ i, Measurable (F i))
    {b q : ℝ} (hq : 2 ≤ q)
    (hF : ∀ i ∈ s, eLpNorm (F i) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω ↦ Real.sqrt ((s.card : ℝ)⁻¹ * ∑ i ∈ s, F i ω ^ 2))
      (ENNReal.ofReal q) μ ≤ ENNReal.ofReal b := by
  let G : Ω → ℝ := fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, F i ω ^ 2
  have hG0 ω : 0 ≤ G ω :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (F i ω))
  have hGm : Measurable G :=
    (Finset.measurable_fun_sum _ fun i _ ↦ (hFm i).pow_const 2).const_mul _
  have h2 : (ENNReal.ofReal (q / 2)) * ENNReal.ofReal 2 = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ q / 2)]
    congr 1
    ring
  have hpow (i : ι) : eLpNorm (fun ω ↦ F i ω ^ 2) (ENNReal.ofReal (q / 2)) μ =
      eLpNorm (F i) (ENNReal.ofReal q) μ ^ (2 : ℕ) := by
    simpa only [Real.rpow_two, sq_abs, Real.norm_eq_abs, h2, ENNReal.rpow_two] using
      (eLpNorm_norm_rpow (p := ENNReal.ofReal (q / 2)) (F i)
        (hFm i).aestronglyMeasurable two_pos)
  have hc : eLpNorm G (ENNReal.ofReal (q / 2)) μ ≤ ENNReal.ofReal b ^ (2 : ℕ) := by
    rcases Nat.eq_zero_or_pos s.card with hs | hs
    · simp [G, hs]
    have hh : G = ((s.card : ℝ)⁻¹ : ℝ) • ∑ i ∈ s, (fun ω ↦ F i ω ^ 2) := by
      funext ω
      simp only [G, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [hh, eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast hs : (0 : ℝ) < s.card), ENNReal.ofReal_natCast]
    have hn := eLpNorm_sum_le (μ := μ) (p := ENNReal.ofReal (q / 2)) (s := s) (f := fun i ω ↦ F i ω ^ 2)
      (ENNReal.one_le_ofReal.2 (by linarith only [hq]))
    refine (mul_le_mul_right (hn.trans (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal b ^ (2 : ℕ)) fun i hi ↦ ?_)) _).trans ?_
    · rw [hpow]
      exact pow_le_pow_left' (hF i hi) _
    · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      rw [ENNReal.inv_mul_cancel (show (s.card : ℝ≥0∞) ≠ 0 by exact_mod_cast hs.ne')
        (ENNReal.natCast_ne_top s.card), one_mul]
  have hr : ENNReal.ofReal q * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (q / 2) := by
    rw [← ENNReal.ofReal_mul (by linarith only [hq] : 0 ≤ q)]
    congr 1
    ring
  have H := eLpNorm_norm_rpow (μ := μ) (p := ENNReal.ofReal q) G hGm.aestronglyMeasurable
    (by norm_num : (0 : ℝ) < 1 / 2)
  change eLpNorm (fun ω ↦ Real.sqrt (G ω)) (ENNReal.ofReal q) μ ≤ _
  simp only [Real.norm_of_nonneg (hG0 _), ← Real.sqrt_eq_rpow, hr] at H
  rw [H]
  refine (ENNReal.rpow_le_rpow hc (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem blk_potential_cover_log (d : ℕ) {k l : ℤ} (hkl : k ≤ l) :
    Real.sqrt (Real.log (1 + ((3 ^ (d * (l - k).toNat) : ℕ) : ℝ))) ≤
      Real.sqrt (1 + (d : ℝ) * Real.log 3) * (1 + ((l : ℝ) - k)) := by
  let D : ℝ := (d : ℝ) * Real.log 3
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  let n : ℕ := 3 ^ (d * (l - k).toNat)
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.one_le_iff_ne_zero.2 (by dsimp only [n]; positivity))
  have hlog : Real.log (1 + n) ≤ 1 + D * ((l : ℝ) - k) := by
    have hh := Real.log_le_log (by positivity : 0 < 1 + (n : ℝ))
      (show 1 + (n : ℝ) ≤ 2 * n by linarith only [hn])
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
    have hlogn : Real.log (n : ℝ) = D * ((l : ℝ) - k) := by
      dsimp only [n, D]
      push_cast
      rw [Real.log_pow]
      have hR : (((l - k).toNat : ℕ) : ℝ) = (l : ℝ) - k := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hkl)
      rw [Nat.cast_mul, hR]
      ring
    rw [hlogn] at hh
    have h2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith only [hh, h2]
  have hΔ : 0 ≤ (l : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hkl)
  have hsΔ : 1 ≤ 1 + ((l : ℝ) - k) := le_add_of_nonneg_right hΔ
  change Real.sqrt (Real.log (1 + (n : ℝ))) ≤ Real.sqrt (1 + D) * (1 + ((l : ℝ) - k))
  have hh : Real.log (1 + n) ≤ (1 + D) * (1 + ((l : ℝ) - k)) := by
    refine hlog.trans ?_
    linarith only [hD, hΔ, show (1 + D) * (1 + ((l : ℝ) - k)) =
      1 + D * ((l : ℝ) - k) + D + ((l : ℝ) - k) by ring]
  refine (Real.sqrt_le_sqrt hh).trans ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ 1 + D)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.2 (Or.inr hsΔ))
    (Real.sqrt_nonneg _)

private theorem blk_potential_sup_moment (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (k l : ℤ), k ≤ l → ∀ (x : Vec d) (q : ℝ), 1 ≤ q →
      let S : (ℤ → ShellField d) → ℝ := fun ω ↦
        (Root.shellSize M.gamma k (cube x l) (ω k)).toReal
      eLpNorm S (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (1 + ((l : ℝ) - k))) := by
  obtain ⟨K, hK, hsize⟩ := Root.eLpNorm_shellSize_le
  let D : ℝ := (d : ℝ) * Real.log 3
  refine ⟨K * (1 + Real.sqrt (1 + D)), by positivity, ?_⟩
  intro M k l hkl x q hq S
  obtain ⟨z, hz⟩ := Root.exists_countA_cube_cover x l k
  let n : ℕ := 3 ^ (d * (l - k).toNat)
  have hroot := blk_potential_cover_log d hkl
  have hΔ : 0 ≤ (l : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hkl)
  have hsΔ : 1 ≤ 1 + ((l : ℝ) - k) := le_add_of_nonneg_right hΔ
  have hSm : Measurable S :=
    ((Root.measurable_shellSize M.gamma k (cube x l)).comp (measurable_pi_apply k)).ennreal_toReal
  let G : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ Root.shellSize M.gamma k (cube x l) (ω k)
  have hS : eLpNorm G (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (K * (Real.sqrt q + Real.sqrt (Real.log (1 + n)))) :=
    hsize d M k (cube x l) n z hz q hq
  have hmono : eLpNorm S (ENNReal.ofReal q) M.P.toMeasure ≤ eLpNorm G (ENNReal.ofReal q) M.P.toMeasure := by
    refine eLpNorm_mono_enorm hSm.aestronglyMeasurable (fun ω ↦ ?_)
    change ‖(G ω).toReal‖ₑ ≤ ‖G ω‖ₑ
    rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
    exact ENNReal.ofReal_toReal_le
  refine hmono.trans (hS.trans ?_)
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.2 hq
  apply ENNReal.ofReal_le_ofReal
  have hh : Real.sqrt q + Real.sqrt (Real.log (1 + n)) ≤
      (1 + Real.sqrt (1 + D)) * Real.sqrt q * (1 + ((l : ℝ) - k)) := by
    calc
      _ ≤ Real.sqrt q + Real.sqrt (1 + D) * (1 + ((l : ℝ) - k)) :=
        add_le_add le_rfl hroot
      _ ≤ Real.sqrt q * (1 + ((l : ℝ) - k)) +
        (Real.sqrt q * Real.sqrt (1 + D)) * (1 + ((l : ℝ) - k)) :=
        add_le_add (le_mul_of_one_le_right (Real.sqrt_nonneg _) hsΔ)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _) hs) (by positivity))
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hK)).trans_eq (by ring)

private theorem blk_potential_norm_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (G : ι → Ω → ℝ) (B : ι → ℝ) {q : ℝ} (hq : 1 ≤ q)
    (hB : ∀ i ∈ s, 0 ≤ B i)
    (hG : ∀ i ∈ s, eLpNorm (G i) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (B i)) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, G i ω) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (∑ i ∈ s, B i) := by
  rw [show (fun ω ↦ ∑ i ∈ s, G i ω) = ∑ i ∈ s, G i from
    funext fun ω ↦ (Finset.sum_apply ω s G).symm, ENNReal.ofReal_sum_of_nonneg hB]
  exact (eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hq)).trans (Finset.sum_le_sum hG)

private theorem blk_potential_geometric_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ L m : ℤ,
      (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (k - m) * (1 + ((m : ℝ) - k))) ≤ B := by
  let f (t : ℕ) := (1 + (t : ℝ)) * ((1 / 3 : ℝ) ^ t)
  have hsum : Summable f := by
    have H := (summable_geometric_of_norm_lt_one (show ‖(1 / 3 : ℝ)‖ < 1 by norm_num)).add
      (summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖(1 / 3 : ℝ)‖ < 1 by norm_num))
    refine H.congr fun t ↦ ?_
    dsimp only [f, Pi.add_apply]
    rw [add_mul, one_mul, pow_one]
  have hf t : 0 ≤ f t := by dsimp only [f]; positivity
  refine ⟨1 + ∑' t, f t, add_pos_of_pos_of_nonneg one_pos (tsum_nonneg hf), ?_⟩
  intro L m
  classical
  let s := Finset.Ioc L m
  let j (k : ℤ) := (m - k).toNat
  have hj : Set.InjOn j s := by
    intro k hk k' hk' hh
    have h := (Finset.mem_Ioc.1 hk).2
    have h' := (Finset.mem_Ioc.1 hk').2
    dsimp only [j] at hh
    omega
  have hval (k : ℤ) (hk : k ∈ s) :
      f (j k) = (3 : ℝ) ^ (k - m) * (1 + ((m : ℝ) - k)) := by
    have hkm := (Finset.mem_Ioc.1 hk).2
    have hR : (j k : ℝ) = (m : ℝ) - k := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hkm)
    have hZ : k - m = -(j k : ℤ) := by dsimp only [j]; omega
    dsimp only [f]
    rw [hR, hZ, zpow_neg, zpow_natCast, one_div, inv_pow, mul_comm]
  calc
    _ = ∑ t ∈ s.image j, f t := by
      rw [Finset.sum_image hj]
      exact Finset.sum_congr rfl fun k hk ↦ (hval k hk).symm
    _ ≤ ∑' t, f t := hsum.sum_le_tsum _ (fun t _ ↦ hf t)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

/-- The `φ_V` part of AZ (e.blk.moments). The weak equation is in the finite
shell-increment form (e.blk.potential), with its sign and the diffusivity of `L₀`. -/
theorem blk_exists_potential_moment_of_sqrt_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → p * Real.sqrt γ ≤ 1 →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (x : Vec d) (L₀ : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      ∀ ξ : Vec d, euclideanNorm ξ = 1 →
        let m : ℤ := L₀ + g
        let V := translateSet x (openCubeSet (originCube d m))
        ∀ ψ : (ℤ → ShellField d) → H10Function V,
          let φ : (ℤ → ShellField d) → ℝ := fun ω ↦
            (3 : ℝ) ^ (-m) * Algsuperdiff.Section4.Support.normalizedL2On V (ψ ω).toH1Function.toFun
          AEStronglyMeasurable φ M.P.toMeasure →
          (∀ᵐ ω ∂M.P.toMeasure, ∀ w : H10Function V,
            (∫ z in V, vecDot ((ψ ω).toH1Function.grad z) (w.toH1Function.grad z)) =
              -(Annealed.sigmaBar M L₀ : ℝ)⁻¹ * ∑ k ∈ Finset.Ioc L₀ m,
                ∫ z in V, vecDot (matVecMul (ω k z) ξ) (w.toH1Function.grad z)) →
          ∀ q : ℝ, 2 ≤ q → eLpNorm φ (ENNReal.ofReal q) M.P.toMeasure ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  classical
  obtain ⟨P, hP, hpot⟩ := Potential.fresh_potential_le d
  obtain ⟨S, hS, hsup⟩ := blk_potential_sup_moment d
  obtain ⟨A, hA, havg⟩ := blk_exists_shell_average_moment d
  obtain ⟨B, hB, hsum⟩ := blk_potential_geometric_sum
  obtain ⟨_, _, hdiff⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨δ, hδ, hdiff⟩ := hdiff cstar hcstar
  obtain ⟨η, hη, hη256, hsmall⟩ := blk_exists_range_smallness_of_sqrt_bound d κ hκ J₀ 1 1 one_pos one_pos
  let D : ℝ := 3 * cstar ^ (-(1 / 2 : ℝ))
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨P * D * (S + A) * B, min δ η, by positivity, lt_min hδ.1 hη, (min_le_right _ _).trans hη256, ?_⟩
  intro γ p hγ hγle hpsγ M hM x L₀ g hg hgh ξ hξ m V ψ φ hφm hψ q hq
  let σ : ℝ := Annealed.sigmaBar M L₀
  let Q : TriadicCube d := originCube d m
  let s := Finset.Ioc L₀ m
  have hσ : 0 < σ := (Annealed.sigmaBar M L₀).2
  have hgap := (hsmall γ p hγ (hγle.trans (min_le_right _ _)) hpsγ g hgh).2.1
  have hm : L₀ ≤ m := by dsimp only [m]; omega
  have hratio (k : ℤ) (hk : k ∈ s) :
      σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ D * Real.sqrt γ := by
    have hk' := Finset.mem_Ioc.1 hk
    have h0 := ((hdiff γ M hM).2 (hγle.trans (min_le_left _ _)) L₀ L₀ le_rfl).2.2
    have h1 : (3 : ℝ) ^ (γ * ((k : ℝ) - L₀)) ≤ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hgap
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      have hh : (k : ℝ) ≤ (L₀ : ℝ) + g := by exact_mod_cast hk'.2
      linarith only [hh]
    rw [show γ * (k : ℝ) = γ * (L₀ : ℝ) + γ * ((k : ℝ) - L₀) by ring,
      Real.rpow_add (by norm_num), ← mul_assoc]
    exact (mul_le_mul h0 h1 (by positivity) (by positivity)).trans_eq (by dsimp only [D]; ring)
  have hV : V = cube x m := by
    ext z
    change z ∈ translateSet x (openCubeSet (originCube d m)) ↔ z ∈ cube x m
    rw [mem_translateSet_iff_sub_mem, cube, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, add_comm (-x), ← sub_eq_add_neg]
  let U (k : ℤ) (ω : ℤ → ShellField d) :=
    (Root.shellSize γ k V (ω k)).toReal
  let F (k : ℤ) (R : TriadicCube d) (ω : ℤ → ShellField d) :=
    matrixNorm (cubeAverageMat R (fun z ↦ ω k (z + x)))
  let Rms (k l : ℤ) (ω : ℤ → ShellField d) :=
    Real.sqrt (((descendantsAtScale Q l).card : ℝ)⁻¹ *
      ∑ R ∈ descendantsAtScale Q l, F k R ω ^ 2)
  let W (k : ℤ) (ω : ℤ → ShellField d) :=
    (3 : ℝ) ^ (k - m) * (3 : ℝ) ^ (γ * (k : ℝ)) * U k ω +
      ∑ l ∈ Finset.Ico k m, (3 : ℝ) ^ (l - m) * Rms k l ω
  have hUn (k : ℤ) (hk : k ∈ s) :
      eLpNorm (U k) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (S * Real.sqrt q * (1 + ((m : ℝ) - k))) := by
    have h := hsup M k m (Finset.mem_Ioc.1 hk).2 x q (by linarith only [hq])
    simpa only [U, hV, hM.1] using h
  have hFn (k l : ℤ) (hl : l ∈ Finset.Ico k m) :
      eLpNorm (Rms k l) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (A * Real.sqrt q * (3 : ℝ) ^ (γ * (k : ℝ)) *
          (3 : ℝ) ^ (-(d : ℝ) * ((l : ℝ) - k) / 2)) := by
    refine blk_potential_rms_moment (fun R ↦ ?_) hq (fun R hR ↦ ?_)
    · simp only [show F k R = fun ω ↦ matrixNorm (cubeAverageMat R (fun z ↦ ω k (z + x))) from rfl,
        matrixNorm_eq_matrixOperatorNorm]
      refine ShellField.continuous_matrixOperatorNorm.measurable.comp
        (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_)
      unfold cubeAverageMat Homogenization.cubeAverage
      apply Measurable.const_mul
      refine (StronglyMeasurable.integral_prod_left' (μ := volume.restrict (cubeSet R))
        (f := fun b : Vec d × (ℤ → ShellField d) ↦ b.2 k (b.1 + x) i j) ?_).measurable
      refine Measurable.stronglyMeasurable ?_
      exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (u := fun (z : Vec d) (ω : ℤ → ShellField d) ↦ ω k (z + x) i j)
        (fun ω ↦ (((ω k).1.1.continuous.comp (continuous_id.add continuous_const))).matrix_elem i j)
        (fun z ↦ ((ShellField.measurable_eval_entry (z + x) i j).comp
          (measurable_pi_apply k)).stronglyMeasurable)).measurable
    · have hlm : l ≤ m := (Finset.mem_Ico.1 hl).2.le
      have hscale := scale_eq_sub_of_mem_descendantsAtScale
        (show l ≤ Q.scale from (Finset.mem_Ico.1 hl).2.le) hR
      have hscale' : R.scale = l := by change R.scale = m - Int.toNat (m - l) at hscale; omega
      simpa only [hscale'] using havg M γ cstar hM k R
        (by simpa only [hscale'] using (Finset.mem_Ico.1 hl).1) x q (by linarith only [hq])

  have hq1 : 1 ≤ q := by linarith only [hq]
  have hmul {Z : (ℤ → ShellField d) → ℝ} {a b : ℝ} (ha : 0 ≤ a)
      (hZ : eLpNorm Z (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal b) :
      eLpNorm (fun ω ↦ a * Z ω) (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (a * b) := by
    change eLpNorm (a • Z) (ENNReal.ofReal q) M.P.toMeasure ≤ _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha, ENNReal.ofReal_mul ha]
    exact mul_le_mul_right hZ _
  let Y (k : ℤ) := (3 : ℝ) ^ (k - m) * (3 : ℝ) ^ (γ * (k : ℝ))
  have hY (k : ℤ) : 0 ≤ Y k := by dsimp only [Y]; positivity
  have hw (k : ℤ) (hk : k ∈ s) :
      eLpNorm (W k) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal ((S + A) * Real.sqrt q * Y k * (1 + ((m : ℝ) - k))) := by
    have hk' := (Finset.mem_Ioc.1 hk).2
    have hΔ : 0 ≤ (m : ℝ) - k := sub_nonneg.2 (by exact_mod_cast hk')
    have hsingle (l : ℤ) (hl : l ∈ Finset.Ico k m) :
        eLpNorm (fun ω ↦ (3 : ℝ) ^ (l - m) * Rms k l ω) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (A * Real.sqrt q * Y k) := by
      refine (hmul (by positivity) (hFn k l hl)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hlk : (k : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Ico.1 hl).1
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hkey : ((l : ℝ) - m) + (-(d : ℝ) * ((l : ℝ) - k) / 2) ≤ (k : ℝ) - m := by
        have hprod := mul_nonneg (sub_nonneg.2 hlk) (sub_nonneg.2 hd')
        nlinarith only [hprod]
      dsimp only [Y]
      rw [show (3 : ℝ) ^ (l - m) = (3 : ℝ) ^ ((l : ℝ) - m) by
        rw [← Int.cast_sub, Real.rpow_intCast],
        show (3 : ℝ) ^ (k - m) = (3 : ℝ) ^ ((k : ℝ) - m) by
        rw [← Int.cast_sub, Real.rpow_intCast]]
      calc
        _ = (A * Real.sqrt q * (3 : ℝ) ^ (γ * (k : ℝ))) *
            (3 : ℝ) ^ (((l : ℝ) - m) + (-(d : ℝ) * ((l : ℝ) - k) / 2)) := by
          rw [Real.rpow_add (by norm_num)]
          ring
        _ ≤ (A * Real.sqrt q * (3 : ℝ) ^ (γ * (k : ℝ))) * (3 : ℝ) ^ ((k : ℝ) - m) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hkey)
            (by positivity)
        _ = _ := by ring
    have hsum' := blk_potential_norm_sum (Finset.Ico k m)
      (fun l ω ↦ (3 : ℝ) ^ (l - m) * Rms k l ω) (fun _ ↦ A * Real.sqrt q * Y k)
      hq1 (fun _ _ ↦ by positivity) hsingle
    have hcard : ((Finset.Ico k m).card : ℝ) = (m : ℝ) - k := by
      rw [Int.card_Ico]
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hk')
    have hpart₁ := hmul (hY k) (hUn k hk)
    have hpart₂ := hsum'.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
    exact ((eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq1)).trans
      (add_le_add hpart₁ hpart₂)).trans (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := mul_nonneg (show 0 ≤ A * Real.sqrt q * Y k by positivity) zero_le_one
        nlinarith only [h])
  have hfor (ω : ℤ → ShellField d) (k : ℤ) (i j : Fin d) :
      Continuous fun z ↦ ω k z i j := ((ω k).1.1.continuous).matrix_elem i j
  have hpt : ∀ᵐ ω ∂M.P.toMeasure, ‖φ ω‖ ≤ P / σ * ∑ k ∈ s, W k ω := by
    filter_upwards [hψ] with ω hwk
    have hVb : Bornology.IsBounded V := hV ▸ (AnomalousScaling.compare_cube_domain x m).1.isBoundedDomain.isBounded
    have hb (k : ℤ) :
        BddAbove ((fun z ↦ matrixNorm (ω k z)) '' V) := by
      simp only [matrixNorm_eq_matrixOperatorNorm]
      have hcont := ShellField.continuous_matrixOperatorNorm.comp (ω k).1.1.continuous
      exact (hVb.isCompact_closure.image hcont).bddAbove.mono (Set.image_mono subset_closure)
    have hsup' (k : ℤ) : sSup ((fun z ↦ matrixNorm (ω k z)) '' V) ≤
        (3 : ℝ) ^ (γ * (k : ℝ)) * U k ω := by
      have hweight : Continuous (Root.shellWeight k (ω k)) := by
        unfold Root.shellWeight
        refine (ShellField.continuous_matrixOperatorNorm.comp (ω k).1.1.continuous).add
          (continuous_const.mul (ShellField.matrixDerivativeNorm_continuous.comp
            (ShellField.deriv (ω k)).continuous)) |>.add
          (continuous_const.mul (ShellField.matrixSecondDerivativeNorm_continuous.comp
            (ShellField.secondDeriv (ω k)).continuous))
      obtain ⟨B, hB⟩ := hVb.isCompact_closure.exists_bound_of_continuousOn hweight.continuousOn
      let S' := ⨆ z ∈ V, ENNReal.ofReal (Root.shellWeight k (ω k) z)
      have hfin : S' ≠ ∞ := ne_of_lt ((iSup₂_le fun z hz ↦ ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (hB z (subset_closure hz)))).trans_lt ENNReal.ofReal_lt_top)
      have h3 : 0 < (3 : ℝ) ^ (-(γ * (k : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
      have hUn' : U k ω = (3 : ℝ) ^ (-(γ * (k : ℝ))) * S'.toReal := by
        change (Root.shellSize γ k V (ω k)).toReal = _
        rw [Root.shellSize, ENNReal.toReal_mul, ENNReal.toReal_ofReal h3.le]
      have hprod : (3 : ℝ) ^ (γ * (k : ℝ)) * U k ω = S'.toReal := by
        rw [hUn', ← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hprod]
      refine csSup_le ?_ ?_
      · obtain ⟨z, hz⟩ := (AnomalousScaling.compare_cube_domain x m).2.1
        exact ⟨_, Set.mem_image_of_mem _ (hV.symm ▸ hz)⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hle : matrixNorm (ω k z) ≤ Root.shellWeight k (ω k) z := by
          rw [matrixNorm_eq_matrixOperatorNorm]
          unfold Root.shellWeight
          exact (le_add_of_nonneg_right
            (mul_nonneg (by positivity) (ShellField.matrixDerivativeNorm_nonneg _))).trans
            (le_add_of_nonneg_right
              (mul_nonneg (by positivity) (ShellField.matrixSecondDerivativeNorm_nonneg _)))
        exact hle.trans ((ENNReal.ofReal_le_iff_le_toReal hfin).1
          (le_iSup₂ (f := fun z _ ↦ ENNReal.ofReal (Root.shellWeight k (ω k) z)) z hz))
    have hpot' := hpot Q x L₀ σ hσ ξ hξ (fun k z ↦ ω k z)
      (fun k _ i j ↦ (hfor ω k i j).aestronglyMeasurable) (fun k _ ↦ hb k) (ψ ω) hwk
    have hφ0 : 0 ≤ φ ω := by
      dsimp only [φ, Algsuperdiff.Section4.Support.normalizedL2On]
      positivity
    rw [Real.norm_of_nonneg hφ0]
    change 3 ^ (-m) * Real.sqrt ((volume V).toReal⁻¹ *
      ∫ z in V, (ψ ω).toH1Function.toFun z ^ 2) ≤ _
    rw [show (volume V).toReal = cubeVolume Q by
      rw [volume_translateSet_eq, volume_openCubeSet_toReal]]
    refine hpot'.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity))
    change (3 : ℝ) ^ (k - m) * sSup ((fun z ↦ matrixNorm (ω k z)) '' V) +
        (∑ l ∈ Finset.Ico k m, (3 : ℝ) ^ (l - m) * Rms k l ω) ≤ W k ω
    dsimp only [W]
    exact add_le_add ((mul_le_mul_of_nonneg_left (hsup' k) (by positivity)).trans_eq (by ring)) le_rfl
  have hscaled (k : ℤ) (hk : k ∈ s) :
      eLpNorm (fun ω ↦ (P / σ) * W k ω) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (P * D * (S + A) * Real.sqrt (q * γ) *
          ((3 : ℝ) ^ (k - m) * (1 + ((m : ℝ) - k)))) := by
    refine (hmul (by positivity) (hw k hk)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hΔ : 0 ≤ (m : ℝ) - k := sub_nonneg.2 (by exact_mod_cast (Finset.mem_Ioc.1 hk).2)
    rw [Real.sqrt_mul (by positivity : 0 ≤ q)]
    dsimp only [Y]
    calc
      _ = (P * (S + A) * Real.sqrt q * ((3 : ℝ) ^ (k - m) * (1 + ((m : ℝ) - k)))) *
          (σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ))) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hratio k hk) (by positivity)).trans_eq (by ring)
  refine (eLpNorm_mono_ae_real hφm hpt).trans ?_
  simp_rw [Finset.mul_sum]
  refine (blk_potential_norm_sum s _ _ hq1
    (fun k hk ↦ by
      have hk' : (k : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ioc.1 hk).2
      have hΔ : 0 ≤ (m : ℝ) - k := sub_nonneg.2 hk'
      positivity) hscaled).trans ?_
  rw [← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hsum L₀ m) (by positivity)).trans_eq
    (by ring))

theorem blk_exists_potential_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (x : Vec d) (L₀ : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      ∀ ξ : Vec d, euclideanNorm ξ = 1 →
        let m : ℤ := L₀ + g
        let V := translateSet x (openCubeSet (originCube d m))
        ∀ ψ : (ℤ → ShellField d) → H10Function V,
          let φ : (ℤ → ShellField d) → ℝ := fun ω ↦
            (3 : ℝ) ^ (-m) * Algsuperdiff.Section4.Support.normalizedL2On V (ψ ω).toH1Function.toFun
          AEStronglyMeasurable φ M.P.toMeasure →
          (∀ᵐ ω ∂M.P.toMeasure, ∀ w : H10Function V,
            (∫ z in V, vecDot ((ψ ω).toH1Function.grad z) (w.toH1Function.grad z)) =
              -(Annealed.sigmaBar M L₀ : ℝ)⁻¹ * ∑ k ∈ Finset.Ioc L₀ m,
                ∫ z in V, vecDot (matVecMul (ω k z) ξ) (w.toH1Function.grad z)) →
          ∀ q : ℝ, 2 ≤ q → eLpNorm φ (ENNReal.ofReal q) M.P.toMeasure ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, h⟩ := blk_exists_potential_moment_of_sqrt_bound d hd cstar hcstar κ hκ J₀
  refine ⟨C, γ₀, hC, hγ₀, fun c hc hc1 γ p hr ↦ ?_⟩
  obtain ⟨_, _, _, _, hpsγ, _⟩ := Proof.recurrence_blockLength_range hκ hc hc1 hγ₀max hr
  exact h γ p hr.1 hr.2.1 hpsγ

end AnomalousScaling.Block
