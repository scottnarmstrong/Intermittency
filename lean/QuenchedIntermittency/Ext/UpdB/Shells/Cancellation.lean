module

public import AnomalousScaling.Exports.Ellipticity
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.cutoffSum
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Root.Defs.Shell
public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Exports.CutoffP3
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.Defs.ShellBand
import QuenchedIntermittency.Ext.Upd.Annulus.BoundedScaling
import QuenchedIntermittency.Ext.UpdB.Shells.DivergenceCube
import QuenchedIntermittency.Ext.UpdB.Shells.DivScaling

/-! # Cancellation in a band of divergence-form shells

Step A2 of `sections/13-bshells.tex` (lines 18–31). The products of two different shells have small
averages on a cube, so the mean square of a band grows linearly with the number of its shells.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency

variable {d : ℕ}

/-- Entrywise bounds for one shell and its first derivatives. -/
theorem shell_entry_bounds {γ M₀ : ℝ} (hM₀ : 0 ≤ M₀) {k : ℤ} {j : ShellField d}
    (h : shellSize γ k Set.univ j ≤ ENNReal.ofReal M₀) (x : Vec d) (a b c : Fin d) :
    |j.val.1 x a b| ≤ M₀ * (3 : ℝ) ^ (γ * (k : ℝ)) ∧
      |fderiv ℝ (fun y ↦ j.val.1 y a b) x (Pi.single c 1)| ≤
        M₀ * (3 : ℝ) ^ (γ * (k : ℝ)) * ((3 : ℝ) ^ k)⁻¹ := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hw : shellWeight k j x ≤ M₀ * (3 : ℝ) ^ (γ * (k : ℝ)) := by
    have h' : ENNReal.ofReal ((3 : ℝ) ^ (-(γ * k))) * ENNReal.ofReal (shellWeight k j x) ≤
        ENNReal.ofReal M₀ := by
      refine le_trans (mul_le_mul_right ?_ _) h
      exact le_iSup₂ (f := fun x (_ : x ∈ Set.univ) ↦ ENNReal.ofReal (shellWeight k j x)) x
        (Set.mem_univ x)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hM₀,
      Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity)] at h'
    rwa [mul_comm]
  have hv := matrixOperatorNorm_nonneg (j x)
  have hd := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv j x)
  have hdd := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv j x)
  unfold shellWeight at hw
  have hdd' : 0 ≤ (3 : ℝ) ^ (2 * k) *
      ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j x) := by positivity
  have hd' := mul_nonneg h3.le hd
  refine ⟨(abs_entry_le_matrixOperatorNorm (j x) a b).trans (by linarith only [hw, hd', hdd']), ?_⟩
  have hD : fderiv ℝ (fun y ↦ j.val.1 y a b) x (Pi.single c 1) =
      ShellField.deriv j x (Pi.single c 1) a b := by
    have hh := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.hasFDerivAt.comp x
      (ShellField.hasFDerivAt j x)
    exact congrArg (fun A : Vec d →L[ℝ] ℝ ↦ A (Pi.single c 1)) hh.fderiv
  have hone : vecNorm (Pi.single c 1 : Vec d) = 1 := by
    simp [vecNorm]
  rw [hD]
  have hop := matrixOperatorNorm_apply_le_matrixDerivativeNorm_mul_vecNorm
    (ShellField.deriv j x) (Pi.single c 1)
  rw [hone, mul_one] at hop
  refine (abs_entry_le_matrixOperatorNorm _ a b).trans (hop.trans ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ h3]
  linarith only [hw, hv, hdd', mul_comm ((3 : ℝ) ^ k)
    (ShellField.matrixDerivativeNorm (ShellField.deriv j x))]

/-- The Euclidean bound on a potential bounds each of its components. -/
theorem ae_potential_entry_le {T : Vec d → Fin d → Fin d → Fin d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hT : AEStronglyMeasurable T volume)
    (hTb : eLpNorm (fun x ↦ Real.sqrt (∑ a, ∑ b, ∑ c, T x a b c ^ 2)) ⊤ volume ≤
      ENNReal.ofReal B) (a b c : Fin d) :
    ∀ᵐ x ∂volume, |T x a b c| ≤ B := by
  let N (u : Fin d → Fin d → Fin d → ℝ) := Real.sqrt (∑ a, ∑ b, ∑ c, u a b c ^ 2)
  have hNc : Continuous N :=
    Continuous.sqrt (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      continuous_finsetSum _ fun c _ ↦
        ((continuous_apply c).comp ((continuous_apply b).comp (continuous_apply a))).pow 2)
  have hN (u : Fin d → Fin d → Fin d → ℝ) : |u a b c| ≤ N u := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    calc
      u a b c ^ 2 ≤ ∑ c, u a b c ^ 2 :=
        Finset.single_le_sum (f := fun c ↦ u a b c ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
      _ ≤ ∑ b, ∑ c, u a b c ^ 2 :=
        Finset.single_le_sum (f := fun b ↦ ∑ c, u a b c ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
      _ ≤ _ :=
        Finset.single_le_sum (f := fun a ↦ ∑ b, ∑ c, u a b c ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ a)
  change eLpNorm (fun x ↦ N (T x)) ⊤ volume ≤ _ at hTb
  rw [eLpNorm_exponent_top (hNc.comp_aestronglyMeasurable hT)] at hTb
  filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := fun x ↦ N (T x))] with x hx
  have h := hx.trans hTb
  rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.ofReal_le_ofReal_iff hB] at h
  exact (hN (T x)).trans h

/-- The average over a cube of the product of an entry of the shell `i` and the
same entry of a larger shell `j` decays with the ratio of the scales. -/
private theorem divForm_pair_average {ω : ℤ → ShellField d} {γ M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hω : ∀ l : ℤ, shellSize γ l Set.univ (ω l) ≤ ENNReal.ofReal M₁) {i j n : ℤ} (hjn : j ≤ n)
    (hT : ∃ T : Vec d → Fin d → Fin d → Fin d → ℝ, AEStronglyMeasurable T volume ∧
      eLpNorm (fun x ↦ Real.sqrt (∑ a, ∑ b, ∑ c, T x a b c ^ 2)) ⊤ volume ≤
        ENNReal.ofReal (M₁ * (3 : ℝ) ^ ((1 + γ) * (i : ℝ))) ∧
      ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ a b : Fin d,
        ∫ x, (ω i).val.1 x a b * φ x =
          -∑ c, ∫ x, T x a b c * fderiv ℝ φ x (Pi.single c 1))
    (z : Vec d) (a b : Fin d) :
    |volumeAverage (cube z n) (fun x ↦ (ω i).val.1 x a b * (ω j).val.1 x a b)| ≤
      3 * d * M₁ ^ 2 * (3 : ℝ) ^ (γ * ((i : ℝ) + j)) * ((3 : ℝ) ^ (j - i))⁻¹ := by
  obtain ⟨T, hTm, hTb, hdiv⟩ := hT
  have hc (k : ℤ) : ContDiff ℝ 1 (fun x ↦ (ω k).val.1 x a b) :=
    ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.contDiff.comp
      (ω k).contDiff_two).of_le (by norm_num)
  have hbd : 0 ≤ M₁ * (3 : ℝ) ^ ((1 + γ) * (i : ℝ)) := by positivity
  have hTc (c : Fin d) := ae_potential_entry_le hbd hTm hTb a b c
  have h := divForm_cube_pairing_bound (T := fun c x ↦ T x a b c) (hc i).continuous (hc j)
    (fun c ↦ (show Continuous fun u : Fin d → Fin d → Fin d → ℝ ↦ u a b c from
      (continuous_apply c).comp ((continuous_apply b).comp
        (continuous_apply a))).comp_aestronglyMeasurable hTm)
    (by positivity) hbd (by positivity)
    (fun x ↦ (shell_entry_bounds hM₁ (hω i) x a b a).1)
    (fun x ↦ (shell_entry_bounds hM₁ (hω j) x a b a).1)
    (fun x c ↦ (shell_entry_bounds hM₁ (hω j) x a b c).2) hTc
    (fun φ hφ hφc ↦ hdiv φ hφ hφc a b) z n
  refine h.trans ?_
  have hj3 : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
  have hi3 : (0 : ℝ) < (3 : ℝ) ^ i := by positivity
  have hnj : ((3 : ℝ) ^ n)⁻¹ ≤ ((3 : ℝ) ^ j)⁻¹ :=
    inv_anti₀ hj3 (zpow_le_zpow_right₀ (by norm_num) hjn)
  have hsplit : (3 : ℝ) ^ ((1 + γ) * (i : ℝ)) = (3 : ℝ) ^ i * (3 : ℝ) ^ (γ * (i : ℝ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hsum : (3 : ℝ) ^ (γ * ((i : ℝ) + j)) = (3 : ℝ) ^ (γ * (i : ℝ)) * (3 : ℝ) ^ (γ * (j : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [hsplit, hsum, zpow_sub₀ (by norm_num), inv_div, div_eq_mul_inv (2 * _)]
  set u := (3 : ℝ) ^ (γ * (i : ℝ))
  set v := (3 : ℝ) ^ (γ * (j : ℝ))
  have hu : 0 < u := by dsimp only [u]; positivity
  have hv : 0 < v := by dsimp only [v]; positivity
  calc
    _ ≤ (d : ℝ) * (M₁ * ((3 : ℝ) ^ i * u)) *
        (M₁ * v * ((3 : ℝ) ^ j)⁻¹ + 2 * (M₁ * v) * ((3 : ℝ) ^ j)⁻¹) := by gcongr
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- A decaying off-diagonal part does not change the linear growth of a quadratic form. -/
private theorem sum_band_products_le {q : ℤ → ℤ → ℝ} {A B : ℝ} (hB : 0 ≤ B)
    {k m : ℤ} (hsymm : ∀ i j, q i j = q j i)
    (hdiag : ∀ i ∈ Finset.Ioc k m, q i i ≤ A)
    (hoff : ∀ i ∈ Finset.Ioc k m, ∀ j ∈ Finset.Ioc k m, i < j →
      q i j ≤ B * ((3 : ℝ) ^ (j - i))⁻¹) (r : ℕ) (hr : m = k + r) :
    ∑ i ∈ Finset.Ioc k m, ∑ j ∈ Finset.Ioc k m, q i j ≤ r * (A + B) := by
  subst hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hset : Finset.Ioc k (k + ((r + 1 : ℕ) : ℤ)) =
        insert (k + r + 1) (Finset.Ioc k (k + r)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      push_cast
      omega
    have hnot : k + (r : ℤ) + 1 ∉ Finset.Ioc k (k + r) := by simp
    have hsub : Finset.Ioc k (k + (r : ℤ)) ⊆ Finset.Ioc k (k + ((r + 1 : ℕ) : ℤ)) := by
      rw [hset]; exact Finset.subset_insert _ _
    have htop : k + (r : ℤ) + 1 ∈ Finset.Ioc k (k + ((r + 1 : ℕ) : ℤ)) := by
      rw [hset]; exact Finset.mem_insert_self _ _
    have ih' := ih (fun i hi ↦ hdiag i (hsub hi))
      (fun i hi j hj ↦ hoff i (hsub hi) j (hsub hj))
    have hcross : ∑ i ∈ Finset.Ioc k (k + (r : ℤ)), q i (k + r + 1) ≤ B * (1 / 2) := by
      have hle : ∑ i ∈ Finset.Ioc k (k + (r : ℤ)), q i (k + r + 1) ≤
          ∑ i ∈ Finset.Ioc k (k + (r : ℤ)), B * ((3 : ℝ) ^ (k + r + 1 - i))⁻¹ :=
        Finset.sum_le_sum fun i hi ↦ hoff i (hsub hi) _ htop
          (by have := (Finset.mem_Ioc.1 hi).2; omega)
      refine hle.trans ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hB
      have hgeo : ∀ s : ℕ, ∑ i ∈ Finset.Ioc k (k + (s : ℤ)), ((3 : ℝ) ^ (k + s + 1 - i))⁻¹ =
          1 / 2 * (1 - ((3 : ℝ) ^ s)⁻¹) := by
        intro s
        induction s with
        | zero => simp
        | succ s ihs =>
          have hs : Finset.Ioc k (k + ((s + 1 : ℕ) : ℤ)) =
              insert (k + s + 1) (Finset.Ioc k (k + s)) := by
            ext x
            simp only [Finset.mem_Ioc, Finset.mem_insert]
            push_cast
            omega
          rw [hs, Finset.sum_insert (by simp)]
          have he : ∀ i ∈ Finset.Ioc k (k + (s : ℤ)),
              ((3 : ℝ) ^ (k + ((s + 1 : ℕ) : ℤ) + 1 - i))⁻¹ =
                (3 : ℝ)⁻¹ * ((3 : ℝ) ^ (k + s + 1 - i))⁻¹ := by
            intro i _
            rw [← mul_inv, ← zpow_one_add₀ (by norm_num)]
            congr 2
            push_cast
            ring
          rw [Finset.sum_congr rfl he, ← Finset.mul_sum, ihs,
            show k + ((s + 1 : ℕ) : ℤ) + 1 - (k + s + 1) = 1 by push_cast; ring, pow_succ]
          norm_num
          ring
      rw [hgeo r]
      have : 0 ≤ ((3 : ℝ) ^ r)⁻¹ := by positivity
      linarith only [this]
    rw [hset, Finset.sum_insert hnot, Finset.sum_insert hnot]
    simp only [Finset.sum_insert hnot, Finset.sum_add_distrib]
    have hd := hdiag _ htop
    have hs : ∑ j ∈ Finset.Ioc k (k + (r : ℤ)), q (k + r + 1) j =
        ∑ j ∈ Finset.Ioc k (k + (r : ℤ)), q j (k + r + 1) :=
      Finset.sum_congr rfl fun j _ ↦ hsymm _ _
    rw [hs]
    push_cast
    linarith only [ih', hcross, hd]

/-- Step A2 of the proof of Theorem 3.23 (cancellation, e.bsA.cancel, `13-bshells.tex:18–20`). For a
law with bounded divergence-form shells with constant `M₁`: almost surely, for every cube
`Q = z + □_n` and every `r ≥ 1`, with `k = n − 2 − r` and `𝐊_r = 𝐤_{n−2} − 𝐤_k` (AZ's `cutoffSum`),
`⨍_{P ∈ 𝒬_k(Q)} |(𝐊_r)_P|² ≤ C(d) M₁² r 3^{2γ(n−2)}`; `(𝐊_r)_P` is the entrywise mean over `P`,
`|·|` the operator norm, `𝒬_k(Q)` the subcubes `z + latticePt k y + □_k`, `y ∈ cellIndex d k n`. -/
theorem divForm_cancellation (d : ℕ) (hd : 2 ≤ d) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ M1 : ℝ, 0 < M1 → (∀ᵐ ω ∂M.P.toMeasure, IsDivFormShell (ω 0) M1) →
    ∀ᵐ ω ∂M.P.toMeasure, ∀ (z : Vec d) (n : ℤ) (r : ℕ), 1 ≤ r →
      let k : ℤ := n - 2 - r
      cellAvg (cellIndex d k n) (fun y ↦ Book.Ch02.matrixOperatorNorm (Matrix.of fun a b ↦
          volumeAverage (cube (z + latticePt k (y : Fin d → ℤ)) k)
            (fun x ↦ (cutoffSum (n - 2) ω x - cutoffSum k ω x) a b)) ^ 2) ≤
        Cd * M1 ^ 2 * r * (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2)) := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  refine ⟨d ^ 2 * (1 + 3 * d), by positivity, ?_⟩
  intro cstar _ _ γ hγ _ M hM _ M1 hM1 hdivs
  filter_upwards [ae_shellSize_le_of_bounded M (hdivs.mono fun _ h ↦ h.1),
    ae_divFormShell_potentials M hM1.le hdivs] with ω hω hT z n r hr k
  rw [hM.1] at hω hT
  have hkn : k ≤ n := by dsimp only [k]; omega
  have hkm : k ≤ n - 2 := by dsimp only [k]; omega
  let G := (3 : ℝ) ^ (2 * γ * ((n : ℝ) - 2))
  have hG : 0 < G := by dsimp only [G]; positivity
  let K (a b : Fin d) (x : Vec d) := shellBand ω k (n - 2) x a b
  have hKc (a b : Fin d) : Continuous (K a b) := (contDiff_shellBand ω k (n - 2) a b).continuous
  have hint {f : Vec d → ℝ} (hf : Continuous f) (y : Vec d) (l : ℤ) :
      IntegrableOn f (cube y l) :=
    (hf.continuousOn.integrableOn_compact
      (compare_cube_domain y l).1.isBoundedDomain.isBounded.isCompact_closure).mono_set subset_closure
  have hsumavg (y : Vec d) (l : ℤ) : volumeAverage (cube y l) (fun x ↦ ∑ a, ∑ b, K a b x ^ 2) =
      ∑ a, ∑ b, volumeAverage (cube y l) (fun x ↦ K a b x ^ 2) := by
    rw [volumeAverage_sum Finset.univ (fun a x ↦ ∑ b, K a b x ^ 2)
      fun a _ ↦ hint (continuous_finsetSum _ fun b _ ↦ (hKc a b).pow 2) y l]
    exact Finset.sum_congr rfl fun a _ ↦ volumeAverage_sum Finset.univ (fun b x ↦ K a b x ^ 2)
      fun b _ ↦ hint ((hKc a b).pow 2) y l
  -- Jensen on each subcube and the mean over the subcubes
  have hjensen (y : Vec d) (a b : Fin d) :
      volumeAverage (cube y k) (K a b) ^ 2 ≤ volumeAverage (cube y k) (fun x ↦ K a b x ^ 2) := by
    obtain ⟨hU, -, hfin, hvol⟩ := compare_cube_domain y k
    have h := chain_sq_split (A := cube y k) hfin (by rw [hvol]; positivity)
      (φ := K a b) ((memLp_two_iff_integrable_sq
        (hKc a b).aestronglyMeasurable).2 (hint ((hKc a b).pow 2) y k)) 0
    simp only [sub_zero] at h
    rw [h]
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have hfrob (y : Vec d) : matrixOperatorNorm (Matrix.of fun a b ↦
        volumeAverage (cube y k) (K a b)) ^ 2 ≤
      volumeAverage (cube y k) (fun x ↦ ∑ a, ∑ b, K a b x ^ 2) := by
    refine (pow_le_pow_left₀ (matrixOperatorNorm_nonneg _)
      (matrixOperatorNorm_le_matrixFrobeniusNorm _) 2).trans ?_
    rw [matrixFrobeniusNorm, Real.sq_sqrt (matrixFrobeniusNormSq_nonneg _)]
    have hs : volumeAverage (cube y k) (fun x ↦ ∑ a, ∑ b, K a b x ^ 2) =
        ∑ a, ∑ b, volumeAverage (cube y k) (fun x ↦ K a b x ^ 2) := by
      exact hsumavg y k
    rw [hs]
    exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hjensen y a b
  -- the mean square of one entry over the large cube
  have hentry (a b : Fin d) :
      volumeAverage (cube z n) (fun x ↦ K a b x ^ 2) ≤ r * (M1 ^ 2 * G + 3 * d * M1 ^ 2 * G) := by
    rcases shellBand_eq_sum ω hkm with ⟨-, hsum⟩ | hzero
    · let j (i : ℤ) (x : Vec d) := (ω i).val.1 x a b
      have hjc (i : ℤ) : Continuous (j i) :=
        ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.contDiff.comp
          (ω i).contDiff_two).continuous
      let q (i i' : ℤ) := volumeAverage (cube z n) (fun x ↦ j i x * j i' x)
      have hexp : volumeAverage (cube z n) (fun x ↦ K a b x ^ 2) =
          ∑ i ∈ Finset.Ioc k (n - 2), ∑ i' ∈ Finset.Ioc k (n - 2), q i i' := by
        have he (x : Vec d) : K a b x ^ 2 =
            ∑ i ∈ Finset.Ioc k (n - 2), ∑ i' ∈ Finset.Ioc k (n - 2), j i x * j i' x := by
          rw [← Finset.sum_mul_sum, ← pow_two]
          congr 1
          change shellBand ω k (n - 2) x a b = _
          rw [hsum, Matrix.sum_apply]
        simp only [he]
        rw [volumeAverage_sum _ (fun i x ↦ ∑ i' ∈ Finset.Ioc k (n - 2), j i x * j i' x) fun i _ ↦
          hint (continuous_finsetSum _ fun i' _ ↦ (hjc i).mul (hjc i')) z n]
        exact Finset.sum_congr rfl fun i _ ↦ volumeAverage_sum _ (fun i' x ↦ j i x * j i' x)
          fun i' _ ↦ hint ((hjc i).mul (hjc i')) z n
      have hpow {i i' : ℤ} (hi : i ∈ Finset.Ioc k (n - 2)) (hi' : i' ∈ Finset.Ioc k (n - 2)) :
          (3 : ℝ) ^ (γ * ((i : ℝ) + i')) ≤ G := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h₁ : (i : ℝ) ≤ n - 2 := by exact_mod_cast (Finset.mem_Ioc.1 hi).2
        have h₂ : (i' : ℝ) ≤ n - 2 := by exact_mod_cast (Finset.mem_Ioc.1 hi').2
        nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hγ.le]
      rw [hexp]
      refine sum_band_products_le (by positivity)
        (fun i i' ↦ by simp only [q, mul_comm]) (fun i hi ↦ ?_) (fun i hi i' hi' hlt ↦ ?_) r
        (by dsimp only [k]; ring)
      · obtain ⟨-, -, hfin, hvol⟩ := compare_cube_domain z n
        have hv : 0 < (volume (cube z n)).toReal := by rw [hvol]; positivity
        have hb (x : Vec d) : j i x * j i x ≤ M1 ^ 2 * G := by
          have h := (shell_entry_bounds hM1.le (hω i) x a b a).1
          have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
          rw [sq_abs, mul_pow, ← Real.rpow_mul_natCast (by norm_num)] at hs
          change (ω i).val.1 x a b * (ω i).val.1 x a b ≤ _
          rw [← pow_two]
          refine hs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          convert hpow hi hi using 2
          push_cast
          ring
        dsimp only [q, volumeAverage]
        rw [inv_mul_le_iff₀ hv]
        refine (setIntegral_mono (hint ((hjc i).mul (hjc i)) z n)
          (integrableOn_const hfin) hb).trans_eq ?_
        rw [setIntegral_const, smul_eq_mul, measureReal_def]
      · refine (le_abs_self _).trans ((divForm_pair_average hM1.le hω
          (by have := (Finset.mem_Ioc.1 hi').2; omega) (hT i) z a b).trans ?_)
        have := hpow hi hi'
        gcongr
    · have h0 : (fun x ↦ K a b x ^ 2) = fun _ ↦ 0 := funext fun x ↦ by
        dsimp only [K]
        rw [hzero x]
        simp
      rw [h0]
      simp only [volumeAverage, integral_zero, mul_zero]
      positivity
  have hfin := (finite_cellIndex_of_le (d := d) hkn).fintype
  have hF : Continuous fun x ↦ ∑ a, ∑ b, K a b x ^ 2 :=
    continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ (hKc a b).pow 2
  have havg := volumeAverage_cube_eq_cellAvg hkn z (hint hF z n)
  calc
    _ ≤ cellAvg (cellIndex d k n) fun y ↦
        volumeAverage (cube (z + (3 : ℝ) ^ k • fun i ↦ (y.1 i : ℝ)) k)
          (fun x ↦ ∑ a, ∑ b, K a b x ^ 2) := by
      simp only [cellAvg, finsum_eq_sum_of_fintype]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ hfrob _) (Nat.cast_nonneg _)
    _ = volumeAverage (cube z n) (fun x ↦ ∑ a, ∑ b, K a b x ^ 2) := havg.symm
    _ = ∑ a, ∑ b, volumeAverage (cube z n) (fun x ↦ K a b x ^ 2) := by
      exact hsumavg z n
    _ ≤ ∑ _a : Fin d, ∑ _b : Fin d, (r : ℝ) * (M1 ^ 2 * G + 3 * d * M1 ^ 2 * G) :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hentry a b
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end QuenchedIntermittency
