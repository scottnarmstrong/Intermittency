module

public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Prelim.HomogDet.ExcessDecay
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# One step of localized excess decay

Equation `e.pre.onestep` of AZ (`sections/05-preliminaries.tex:338-343`).
The right-hand side is extended nonnegative real so it also covers a forcing
whose Hölder seminorm is infinite.
-/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal Topology

namespace AnomalousScaling.Prelim

theorem exists_localizedStepConstants (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ (k : ℕ) (ε : ℝ), 4 ≤ k ∧ ε ∈ Set.Ioc 0 1 ∧ ε ≤ A⁻¹ * (1 / 4 : ℝ) ^ 4 ∧
      A * ((3 : ℝ) ^ (-((k : ℝ) / 2)) +
        (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * (1 / 4 : ℝ) ^ (-4 : ℝ) * ε) ≤
          (3 : ℝ) ^ (-((k : ℝ) / 4)) := by
  have hlim : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ (-((n : ℝ) / 4))) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦ (n : ℝ) / 4) atTop atTop :=
      tendsto_atTop_atTop_of_monotone
        (fun _ _ h ↦ div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))
        (fun b ↦ by
          obtain ⟨n, hn⟩ := exists_nat_gt (4 * b)
          exact ⟨n, by linarith⟩)
    exact (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num : (1 : ℝ) < 3)).comp
      (harg.atTop_mul_const_of_neg (show (-1 : ℝ) < 0 by norm_num) |>.congr fun _ ↦ mul_neg_one _)
  obtain ⟨k, hk, hsmall⟩ := ((eventually_ge_atTop (4 : ℕ)).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < (2 * A)⁻¹ by positivity)))).exists
  let r := (3 : ℝ) ^ (-((k : ℝ) / 4))
  let B := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * (1 / 4 : ℝ) ^ (-4 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hB : 0 < B := by dsimp [B]; positivity
  let ε := min 1 (min (A⁻¹ * (1 / 4 : ℝ) ^ 4) (r / (2 * A * B)))
  refine ⟨k, ε, hk, ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)),
    min_le_left _ _⟩, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have hε : ε ≤ r / (2 * A * B) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall' : r * (2 * A) ≤ 1 :=
    (lt_div_iff₀ (by positivity : 0 < 2 * A)).1 (by simpa only [one_div] using hsmall) |>.le
  have hhalf : (3 : ℝ) ^ (-((k : ℝ) / 2)) = r * r := by
    dsimp [r]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  rw [hhalf]
  change A * (r * r + B * ε) ≤ r
  have hfirst := mul_le_mul_of_nonneg_right hsmall' hr.le
  have hsecond := (le_div_iff₀ (by positivity : 0 < 2 * A * B)).1 hε
  linarith only [hfirst, hsecond]

/-- At sufficiently small homogenization error, the excess on the concentric
cube contracts by `3^{-k/4}`, up to the slope and normalized forcing terms. -/
theorem exists_localizedExcess_oneStep (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (ε C : ℝ), 4 ≤ k ∧ ε ∈ Set.Ioc 0 1 ∧ 1 ≤ C ∧
      ∀ (R : Mat d), R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (j : ℤ) (b : CoeffField d), IsUniformlyElliptic (rotCube R x j) b →
      ∀ (H : Mat d), matTranspose H = -H →
      ∀ (σbar : ℤ → ℝ), 0 < σbar j →
      ∀ (g : Vec d → Vec d), MemVectorL2 (rotCube R x j) g →
      ∀ (u : H1Function (rotCube R x j)), IsDivFormWeakSolutionOn b (rotCube R x j) u g →
      ∀ (c : ℝ) (ξ : Vec d), IsAffineMinimizer (rotCube R x j) u.toFun c ξ →
      let e := homogErrorS (1 / 32) R x j (fun y ↦ b y - H) (σbar j)
      e ≤ ε →
      ENNReal.ofReal (affineExcess (rotCube R x (j - k)) u.toFun) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (-((k : ℝ) / 4)) * affineExcess (rotCube R x j) u.toFun) +
          ENNReal.ofReal C *
            (ENNReal.ofReal (e * slopeMagnitude ξ) + sizeDelta σbar j (rotCube R x j) g) := by
  obtain ⟨A, hA, hdecay⟩ := exists_excessDecay_rotCube d
  obtain ⟨D, hD, hholder⟩ := fracSeminorm_le_holderHalfSeminorm d
  obtain ⟨k, ε, hk, hε, hgate, hcontract⟩ := exists_localizedStepConstants d hA
  let F := A * (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * (1 / 4 : ℝ) ^ (-7 : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  let C := max 1 (F * max 1 D)
  refine ⟨k, ε, C, hk, hε, le_max_left _ _, ?_⟩
  intro R hR x j b hb H hH σbar hσ g hg u hu c ξ hξ e he
  let U := rotCube R x j
  have hcoef : 0 < (σbar j)⁻¹ * (3 : ℝ) ^ ((j : ℝ) / 2) := by positivity
  by_cases hfin : holderHalfSeminorm U g = ∞
  · have hδ : sizeDelta σbar j U g = ∞ := by
      rw [sizeDelta, hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hcoef).ne']
    change _ ≤ _ + ENNReal.ofReal C * (_ + sizeDelta σbar j U g)
    rw [hδ, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (lt_of_lt_of_le zero_lt_one
      (le_max_left 1 _))).ne', add_top]
    exact le_top
  have hgfrac := hholder (1 / 4) (by norm_num) R hR x j g
  have hfracfin : fracSeminorm (1 / 4) U g ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hgfrac
  have hforcing := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hgfrac
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hforcing
  have hf : (σbar j)⁻¹ * (3 : ℝ) ^ ((1 / 4 : ℝ) * j) *
      (fracSeminorm (1 / 4) U g).toReal ≤ D * (sizeDelta σbar j U g).toReal := by
    refine (mul_le_mul_of_nonneg_left hforcing (by positivity)).trans_eq ?_
    rw [sizeDelta, ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef.le]
    rw [show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num,
      show (j : ℝ) / 2 = (1 / 4 : ℝ) * j + (1 / 4 : ℝ) * j by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    ring
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain hR x j).2.1.measure_lt_top.ne
  have hb' : IsUniformlyElliptic U (fun y ↦ b y - H) := by
    have hneg : matTranspose (-H) = -(-H) := by
      rw [show matTranspose (-H) = -matTranspose H from Matrix.transpose_neg H, hH]
    simpa only [sub_eq_add_neg] using hb.add_constant_skew hneg
  have he' : homogError ((1 / 4 : ℝ) / 8) .infinity (.finite 2) R x j
      (fun y ↦ b y - H) (σbar j) = e := by
    rw [show (1 / 4 : ℝ) / 8 = 1 / 32 by norm_num]
    rfl
  have h := hdecay R hR x j _ hb' _ hσ (1 / 4) (by norm_num) le_rfl g hg hfracfin u
    (isDivFormWeakSolutionOn_sub_const_of_skew hH hu) (he' ▸ he.trans hgate) k
    (by omega) c ξ hξ
  rw [he'] at h
  have hmain : A * ((3 : ℝ) ^ (-((k : ℝ) / 2)) +
      (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * (1 / 4 : ℝ) ^ (-4 : ℝ) * e) ≤
        (3 : ℝ) ^ (-((k : ℝ) / 4)) :=
    (by gcongr : _ ≤ A * ((3 : ℝ) ^ (-((k : ℝ) / 2)) +
        (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * k) * (1 / 4 : ℝ) ^ (-4 : ℝ) * ε)).trans hcontract
  have he0 : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  have heξ : 0 ≤ e * slopeMagnitude ξ := mul_nonneg he0 (slopeMagnitude_nonneg _)
  have hC1 : F ≤ C :=
    (le_mul_of_one_le_right hF.le (le_max_left 1 D)).trans (le_max_right 1 _)
  have hCD : F * D ≤ C :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 D) hF.le).trans (le_max_right 1 _)
  have hδfin : sizeDelta σbar j U g ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  change _ ≤ _ + ENNReal.ofReal C * (ENNReal.ofReal (e * slopeMagnitude ξ) + sizeDelta σbar j U g)
  rw [← ENNReal.ofReal_toReal hδfin, ← ENNReal.ofReal_add heξ ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_left 1 _)),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) (affineExcess_nonneg ..)) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right hmain (affineExcess_nonneg ..)) ?_)
  change F * (_ + _) ≤ _
  calc
    _ ≤ F * (e * slopeMagnitude ξ + D * (sizeDelta σbar j U g).toReal) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hf _) hF.le
    _ ≤ C * (e * slopeMagnitude ξ + (sizeDelta σbar j U g).toReal) := by
      rw [mul_add, mul_add, ← mul_assoc F D]
      exact add_le_add (mul_le_mul_of_nonneg_right hC1 heξ)
        (mul_le_mul_of_nonneg_right hCD ENNReal.toReal_nonneg)

end AnomalousScaling.Prelim
