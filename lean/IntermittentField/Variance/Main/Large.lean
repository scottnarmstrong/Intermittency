module

public import IntermittentField.Variance.Main.Theta
public import IntermittentField.Variance.Main.Children
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
import IntermittentField.Variance.Main.CondAvg
import IntermittentField.Variance.Main.Basic
import IntermittentField.Variance.Fresh.Geometry
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Block.Objects.Measurable
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The large case `g ≥ j₁h` (`06-genealogy.tex:176`, `:180`)

Grouping the cells by the children of scale `k = m - g - 2` turns `Z₁` into the average over the children of
`A_I(𝔹_{V_I,·}, 𝐓_I)`; given the fresh matrices (independent of the cell matrices) its conditional variance is
at most `p S²`, where `p` bounds the proportion of near children.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

/-- `3^{-d h} ≤ γ` for the block length `h = ⌈κ |log₃ γ|⌉`, `dκ ≥ 1`. -/
theorem crvar2_pow_blockLength_le {κ γ : ℝ} (hκ : 2 / 3 < κ) (hd : 2 ≤ d) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) : ((3 : ℝ) ^ (-(blockLength κ γ))) ^ d ≤ γ := by
  have hlog : Real.logb 3 γ ≤ 0 := Real.logb_nonpos (by norm_num) hγ.le hγ1
  have h1 : κ * |Real.logb 3 γ| ≤ blockLength κ γ := Int.le_ceil _
  rw [abs_of_nonpos hlog] at h1
  have h2 : (3 : ℝ) ^ (-(blockLength κ γ)) ≤ γ ^ κ := by
    calc (3 : ℝ) ^ (-(blockLength κ γ)) = (3 : ℝ) ^ (-((blockLength κ γ : ℤ) : ℝ)) := by
          rw [← Real.rpow_intCast]; simp
      _ ≤ (3 : ℝ) ^ (κ * Real.logb 3 γ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = γ ^ κ := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hγ]
  calc ((3 : ℝ) ^ (-(blockLength κ γ))) ^ d ≤ (γ ^ κ) ^ d := pow_le_pow_left₀ (by positivity) h2 d
    _ = γ ^ (κ * d) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
    _ ≤ γ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hγ hγ1 (by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith)
    _ = γ := Real.rpow_one γ

/-- The cells of `𝒞_n(□_{m-2})` are measurable subsets of `□_m`. -/
theorem crvar2_cell_subset_zero {n m : ℤ} (hnm : n + 2 ≤ m) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (m - 2)) :
    MeasurableSet (cube (latticePt n y) n) ∧ cube (latticePt n y) n ⊆ cube 0 m := by
  obtain ⟨h1, h2⟩ := gndesc_cell_subset (n := n) (s := m) (x := 0) hnm (by simpa using hy)
  exact ⟨h1, by rwa [show latticePt n (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at h2⟩

/-- The average over the cells of `w ψ(𝔹_{V,Q}(Id + 𝐓))` is the average over the children of `A_I`. -/
theorem crvar2_Z1_eq (M : ABKModel d) [NeZero d] {n k m : ℤ} (hnk : n ≤ k) (hkm : k + 2 ≤ m) {g : ℕ}
    (hg : (g : ℤ) = m - (k + 2)) (w : (Fin d → ℤ) → ℝ) (ψ : Mat d → ℝ)
    (hD : ∀ I : cellIndex d k (m - 2), MeasurableSet (cube (latticePt k (I : Fin d → ℤ)) k) ∧
      cube (latticePt k (I : Fin d → ℤ)) k ⊆ cube 0 m ∧ 0 < volume (cube (latticePt k (I : Fin d → ℤ)) k))
    (ω : ℤ → ShellField d) :
    cellAvg (cellIndex d n (m - 2)) (fun y ↦ w y * ψ (cubeMatrix M.nu_pos (k + 2)
        (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω *
        (1 + bkobjT M m (k + 2) (descentCentre n (k + 2) y) ω))) =
      cellAvg (cellIndex d k (m - 2)) fun I : cellIndex d k (m - 2) ↦ crvar2Avg n k w ψ I (crvar2Cell M n k I ω)
        (freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω) := by
  rw [crvar2_cellAvg_group hnk (by omega : k ≤ m - 2)]
  refine congrArg _ (funext fun I ↦ ?_)
  unfold crvar2Avg
  refine congrArg _ (funext fun r ↦ ?_)
  have hr : (r : Fin d → ℤ) ∈ cellIndex d n (k + 2 - 2) := by simp
  have hdc : descentCentre n (k + 2) ((crvar2Equiv hnk (by omega : k ≤ m - 2) (I, r) :
      cellIndex d n (m - 2)) : Fin d → ℤ) = latticePt k (I : Fin d → ℤ) := by
    rw [crvar2Equiv_val, crvar2Fine, gndesc_descentCentre_add (by omega)
      (fun i ↦ by simp only [show k + 2 - 2 - n = k - n by omega]; exact dvd_mul_right _ _) hr]
    exact crvar2_latticePt_smul hnk (I : Fin d → ℤ)
  rw [hdc, crvar2_bkobjT_eq M hnk hkm hg I.2 (hD I)]
  simp only [crvar2Equiv_val]
  rfl

/-- The fresh matrix of a child is measurable. -/
theorem crvar2_measurable_fresh (M : ABKModel d) {n k m : ℤ} (hnk : n ≤ k) (hkm : k + 2 ≤ m) {g : ℕ}
    (hg : (g : ℤ) = m - (k + 2))
    (hD : ∀ I : cellIndex d k (m - 2), MeasurableSet (cube (latticePt k (I : Fin d → ℤ)) k) ∧
      cube (latticePt k (I : Fin d → ℤ)) k ⊆ cube 0 m ∧
      0 < volume (cube (latticePt k (I : Fin d → ℤ)) k)) (I : cellIndex d k (m - 2)) :
    Measurable fun ω ↦ freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω := by
  have := bkobj_measurable_T M m (k + 2) (latticePt k (I : Fin d → ℤ))
  rwa [show bkobjT M m (k + 2) (latticePt k (I : Fin d → ℤ)) =
    freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I)
    from crvar2_bkobjT_eq M hnk hkm hg I.2 (hD I)] at this

/-- The conditional variance of `Z₁` given the fresh matrices is at most `p S²`. -/
theorem crvar2_cond_large (M : ABKModel d) [NeZero d] {cstar γ : ℝ} (hM : IsShellModel M γ cstar)
    {n k m : ℤ} (hnk : n ≤ k) (hkm : k + 2 ≤ m) {g : ℕ} (hg : (g : ℤ) = m - (k + 2))
    {w : (Fin d → ℤ) → ℝ} (hw : ∀ y, |w y| ≤ 1) {ψ : Mat d → ℝ} (hψ : Measurable ψ) {S : ℝ}
    (hS : ∀ A, |ψ A| ≤ S) (hD : ∀ I : cellIndex d k (m - 2), MeasurableSet (cube (latticePt k (I : Fin d → ℤ)) k) ∧
      cube (latticePt k (I : Fin d → ℤ)) k ⊆ cube 0 m ∧ 0 < volume (cube (latticePt k (I : Fin d → ℤ)) k)) {D : ℕ}
    (hD1 : 1 + Real.sqrt d ≤ D) :
    ∫ ω, (cellAvg (cellIndex d k (m - 2)) (fun I : cellIndex d k (m - 2) ↦ crvar2Avg n k w ψ I (crvar2Cell M n k I ω)
        (freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω)) -
      cellAvg (cellIndex d k (m - 2)) (fun I : cellIndex d k (m - 2) ↦ crvar2Theta M n k w ψ I
        (freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω))) ^ 2 ∂M.P.toMeasure ≤
      ((2 * (D : ℝ) + 1) ^ d * ((3 : ℝ) ^ (k + 2 - (m - 2))) ^ d) * S ^ 2 := by
  classical
  have hfin := finite_cellIndex d k (m - 2)
  have := hfin.to_subtype
  have := Fintype.ofFinite (cellIndex d k (m - 2))
  have : Nonempty (cellIndex d k (m - 2)) := ⟨⟨0, crvar2_zero_mem k (m - 2)⟩⟩
  have hTm := crvar2_measurable_fresh M hnk hkm hg hD
  let near (I J : cellIndex d k (m - 2)) : Prop :=
    ∀ i, |(J : Fin d → ℤ) i - (I : Fin d → ℤ) i| ≤ (D : ℤ) * 3 ^ (k + 2 - k).toNat
  have hp (I : cellIndex d k (m - 2)) : ((Finset.univ.filter (near I)).card : ℝ) ≤
      Fintype.card (cellIndex d k (m - 2)) * ((2 * (D : ℝ) + 1) ^ d * ((3 : ℝ) ^ (k + 2 - (m - 2))) ^ d) := by
    have h := Variance.freshShell_card_neighbors_le (d := d) (n := k) (l := m - 2) (s := k + 2)
      (by omega) (by omega) D I
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [mul_assoc] at h
    exact h
  have key := crvar2_cond_avg (μ := M.P.toMeasure) (ι := cellIndex d k (m - 2))
    (U := fun ω I ↦ crvar2Cell M n k I ω) (T := fun ω I ↦
      freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω)
    (fun I ↦ crvar2_aemeasurable_cell M hnk I) (fun I ↦ (hTm I).aemeasurable)
    (crvar2_indep_fresh M hnk hg (fun I : cellIndex d k (m - 2) ↦ (I : Fin d → ℤ))
      (fun I : cellIndex d k (m - 2) ↦ cube (latticePt k (I : Fin d → ℤ)) k) hD)
    (A := fun I u a ↦ crvar2Avg n k w ψ I u a) (fun I ↦ crvar2_measurable_avg w hψ I)
    (S := S) (fun I u a ↦ crvar2_abs_avg_le hw hS I u a) near hp
    (fun I J h ↦ crvar2_indepFun_children M hM hnk hD1 (by exact h))
  simp only [crvar2_cellAvg_eq, inv_mul_eq_div]
  exact key

/-- `Z` and `Z₁` are square integrable and `E (Z - Z₁)² ≤ L² c` if `E ⨍ |𝔹 - 𝔹_{V}(Id + 𝐓)|² ≤ c`. -/
theorem crvar2_err_large (M : ABKModel d) [NeZero d] {n k m : ℤ} (hnk : n ≤ k) (hkm : k + 2 ≤ m)
    {g : ℕ} (hg : (g : ℤ) = m - (k + 2)) {w : (Fin d → ℤ) → ℝ} (hw : ∀ y, |w y| ≤ 1)
    {ψ : Mat d → ℝ} (hψm : Measurable ψ) {S L c : ℝ} (hS : ∀ A, |ψ A| ≤ S)
    (hL : ∀ A B, |ψ A - ψ B| ≤ L * matrixOperatorNorm (A - B)) (hc : 0 ≤ c)
    (hD : ∀ I : cellIndex d k (m - 2), MeasurableSet (cube (latticePt k (I : Fin d → ℤ)) k) ∧
      cube (latticePt k (I : Fin d → ℤ)) k ⊆ cube 0 m ∧
      0 < volume (cube (latticePt k (I : Fin d → ℤ)) k))
    (hap : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
      matInner (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω *
            (1 + bkobjT M m (k + 2) (descentCentre n (k + 2) y) ω))
        (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
          cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) y) (cube (latticePt n y) n) ω *
            (1 + bkobjT M m (k + 2) (descentCentre n (k + 2) y) ω))) ∂M.P.toMeasure ≤
      ENNReal.ofReal c) :
    MemLp (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) 2 M.P.toMeasure ∧
    MemLp (fun ω ↦ cellAvg (cellIndex d k (m - 2)) fun I : cellIndex d k (m - 2) ↦
      crvar2Avg n k w ψ I (crvar2Cell M n k I ω)
        (freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω)) 2 M.P.toMeasure ∧
    ∫ ω, (cellAvg (cellIndex d n (m - 2)) (fun y ↦
        w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) -
      cellAvg (cellIndex d k (m - 2)) fun I : cellIndex d k (m - 2) ↦
        crvar2Avg n k w ψ I (crvar2Cell M n k I ω)
          (freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω)) ^ 2
        ∂M.P.toMeasure ≤ L ^ 2 * c := by
  have hnm : n + 2 ≤ m := by omega
  have hfinK := finite_cellIndex d k (m - 2)
  have hfinN := finite_cellIndex d n (m - 2)
  have hTm := crvar2_measurable_fresh M hnk hkm hg hD
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  let Bc (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) : Mat d :=
    cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω
  let Uc (y : cellIndex d n (m - 2)) (ω : ℤ → ShellField d) : Mat d :=
    cubeMatrix M.nu_pos (k + 2) (descentCentre n (k + 2) (y : Fin d → ℤ))
      (cube (latticePt n (y : Fin d → ℤ)) n) ω *
      (1 + bkobjT M m (k + 2) (descentCentre n (k + 2) (y : Fin d → ℤ)) ω)
  have hBm (y : cellIndex d n (m - 2)) : AEMeasurable (fun ω ↦ Bc y ω) M.P.toMeasure :=
    gndesc_aemeasurable_cubeMatrix M m 0 (crvar2_cell_subset_zero hnm y.2).1
      (crvar2_cell_subset_zero hnm y.2).2
  have hZm : AEMeasurable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) M.P.toMeasure := by
    have h := gndesc_aemeasurable_cellAvg hfinN (μ := M.P.toMeasure)
      (F := fun (y : cellIndex d n (m - 2)) ω ↦ w y * ψ (Bc y ω))
      fun y ↦ (hψm.comp_aemeasurable (hBm y)).const_mul (w y)
    exact h.congr (Filter.Eventually.of_forall fun ω ↦ rfl)
  have hZ₁m : AEMeasurable (fun ω ↦ cellAvg (cellIndex d k (m - 2)) fun I : cellIndex d k (m - 2) ↦
      crvar2Avg n k w ψ I (crvar2Cell M n k I ω)
        (freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω)) M.P.toMeasure := by
    have h := gndesc_aemeasurable_cellAvg hfinK (μ := M.P.toMeasure)
      (F := fun (I : cellIndex d k (m - 2)) ω ↦ crvar2Avg n k w ψ I (crvar2Cell M n k I ω)
        (freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω))
      fun I ↦ crvar2_aemeasurable_avg M hnk w hψm I (hTm I).aemeasurable
    exact h.congr (Filter.Eventually.of_forall fun ω ↦ rfl)
  refine ⟨MemLp.of_bound hZm.aestronglyMeasurable S (.of_forall fun ω ↦ ?_),
    MemLp.of_bound hZ₁m.aestronglyMeasurable S (.of_forall fun ω ↦ ?_), ?_⟩
  · rw [Real.norm_eq_abs]
    refine crvar2_abs_cellAvg_le hfinN hS0 fun y ↦ ?_
    rw [abs_mul]
    exact (mul_le_mul (hw _) (hS _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [Real.norm_eq_abs]
    exact crvar2_abs_cellAvg_le hfinK hS0 fun I ↦ crvar2_abs_avg_le hw hS I _ _
  have hY (ω : ℤ → ShellField d) : (cellAvg (cellIndex d n (m - 2)) (fun y ↦
        w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) -
      cellAvg (cellIndex d k (m - 2)) fun I : cellIndex d k (m - 2) ↦
        crvar2Avg n k w ψ I (crvar2Cell M n k I ω)
          (freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω)) ^ 2 ≤
      L ^ 2 * cellAvg (cellIndex d n (m - 2)) fun y ↦
        matInner (Bc y ω - Uc y ω) (Bc y ω - Uc y ω) := by
    rw [← crvar2_Z1_eq M hnk hkm hg w ψ hD ω]
    exact crvar2_cellAvg_sq_sub_le hfinN hw hL (fun y ↦ Bc y ω) (fun y ↦ Uc y ω)
  refine crvar2_integral_le (mul_nonneg (sq_nonneg L) hc) (fun ω ↦ sq_nonneg _)
    ((hZm.sub hZ₁m).pow_const 2).aestronglyMeasurable ?_
  calc ∫⁻ ω, ENNReal.ofReal ((cellAvg (cellIndex d n (m - 2)) (fun y ↦
        w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) -
      cellAvg (cellIndex d k (m - 2)) fun I : cellIndex d k (m - 2) ↦
        crvar2Avg n k w ψ I (crvar2Cell M n k I ω)
          (freshMatrix M 0 m g (cube (latticePt k (I : Fin d → ℤ)) k) (hD I) ω)) ^ 2) ∂M.P.toMeasure
      ≤ ∫⁻ ω, ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          matInner (Bc y ω - Uc y ω) (Bc y ω - Uc y ω)) ∂M.P.toMeasure :=
        lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_mul (sq_nonneg L)]; exact ENNReal.ofReal_le_ofReal (hY ω)
    _ = ENNReal.ofReal (L ^ 2) * ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          matInner (Bc y ω - Uc y ω) (Bc y ω - Uc y ω)) ∂M.P.toMeasure :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (L ^ 2) * ENNReal.ofReal c := mul_le_mul' le_rfl hap
    _ = _ := (ENNReal.ofReal_mul (sq_nonneg L)).symm

end IntermittentField
