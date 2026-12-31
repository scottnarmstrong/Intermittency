module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.tau
import AnomalousScaling.Block.Start.Cells
import AnomalousScaling.Block.Start.Defect
import AnomalousScaling.Block.Defect3.CellDefect
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Frozen.fresh_field
import AnomalousScaling.Frozen.haar_stationarity
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Proof.Recurrence.FreshMoment
import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# Proposition 3.9: the first scales

Use the fresh multiplier twice, once for the leading moment and once
at order twice as large to control the coefficient of the cell defect.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

open AnomalousScaling.Block AnomalousScaling.Proof Homogenization.Book.Ch02

noncomputable section

private theorem firstScales_log_bound {t s x E : ℝ} (hs : 0 < s) (hE : E ≤ 1 / 2)
    (h : |t - Real.exp x * s| ≤ E * (Real.exp x * s)) :
    0 < t ∧ |Real.log (t / s) - x| ≤ 2 * E := by
  let a := Real.exp x * s
  have ha : 0 < a := mul_pos (Real.exp_pos _) hs
  have hratio : |t / a - 1| ≤ E := by
    rw [← div_self ha.ne', ← sub_div, abs_div, abs_of_pos ha, div_le_iff₀ ha]
    exact h
  have hrlo : 1 / 2 ≤ t / a := by linarith only [(abs_le.mp hratio).1, hE]
  have hr : 0 < t / a := by linarith only [hrlo]
  have ht := (div_pos_iff_of_pos_right ha).mp hr
  refine ⟨ht, ?_⟩
  have he : Real.log (t / s) - x = Real.log (t / a) := by
    rw [Real.log_div ht.ne' hs.ne', Real.log_div ht.ne' ha.ne',
      Real.log_mul (Real.exp_ne_zero _) hs.ne', Real.log_exp]
    ring
  have hlog := Real.log_le_sub_one_of_pos hr
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at hinv
  have hupper := (abs_le.mp hratio).2
  have hnonneg : 0 ≤ E := (abs_nonneg _).trans hratio
  have hinv' : (t / a)⁻¹ - 1 ≤ 2 * E := by
    rw [← one_div, div_sub_one hr.ne', div_le_iff₀ hr]
    linarith only [(abs_le.mp hratio).1, mul_le_mul_of_nonneg_left hrlo (show 0 ≤ 2 * E by positivity)]
  rw [he, abs_le]
  exact ⟨by linarith only [hinv, hinv'], by linarith only [hlog, hupper, hnonneg]⟩

/-- AZ Proposition 3.9 (the first scales). -/
theorem first_scales (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
      0 < structureFunction M n e e' p (n + 2 + g) ∧ structureFunction M n e e' p (n + 2 + g) < ⊤ ∧
      |Real.log ((structureFunction M n e e' p (n + 2 + g)).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤ C * p * Real.sqrt γ := by
  obtain ⟨J₁, hfresh⟩ := AnomalousScaling.fresh_field d hd cstar hcstar κ hκ
  obtain ⟨δi, Ci, hδi, hδi256, hCi, hinner⟩ := (AnomalousScaling.inner_smallest_scale d hd cstar hcstar).2
  let : NeZero d := ⟨by omega⟩
  refine ⟨J₁, ?_⟩
  intro J j J₀ hJ hj hJ₀
  obtain ⟨Cf, cf, hCf, hcf, hcf1, hfresh⟩ := hfresh J j J₀ hJ hj hJ₀
  obtain ⟨Cd, cd, hCd, hcd, hcd1, hdefect⟩ := blk_exists_cell_defect d hd cstar hcstar κ hκ J₀
  let A := (Real.exp (Real.log 3 * J₀) + 1) * Real.exp (2 * Ci)
  let B := 4 * Real.exp 1 * Real.sqrt (1 + A) * Cd
  let C := Cf + 2 * B
  let D := 1 + Ci + 4 * Cf + 4 * Real.exp 1 * Cd + C
  have hCf0 : 0 < Cf := zero_lt_one.trans_le hCf
  have hCi0 : 0 < Ci := zero_lt_one.trans_le hCi
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hCf, hB]
  have hD : 0 < D := by dsimp [D]; positivity
  let c₀ := min (min (cf / 2) cd) (1 / (2 * D))
  refine ⟨2 * C, c₀, by linarith only [hC], lt_min (lt_min (by positivity) hcd) (by positivity),
    (min_le_left _ _).trans ((min_le_right _ _).trans hcd1), ?_⟩
  intro c hc hcc
  have hc2 : 2 * c ≤ cf := by
    have := hcc.trans ((min_le_left _ _).trans (min_le_left (cf / 2) cd))
    linarith
  have hccd : c ≤ cd := hcc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc1 : c ≤ 1 := hccd.trans hcd1
  have hcD : D * c ≤ 1 / 2 := by
    have hh := hcc.trans (min_le_right (min (cf / 2) cd) (1 / (2 * D)))
    have hh' := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp hh
    linarith only [hh']
  obtain ⟨δf, hδf, hδf256, hfresh⟩ := hfresh (2 * c) (by positivity) hc2
  obtain ⟨δd, hδd, hδd256, hdefect⟩ := hdefect c hc hccd
  let δ := min δi (min δf δd)
  have hδ256 : δ ≤ 1 / 256 := (min_le_left _ _).trans hδi256
  refine ⟨δ, lt_min hδi (lt_min hδf hδd), hδ256, ?_⟩
  intro γ p hr M hM hR n e e' he he' g hgh
  have hγ : 0 < γ := hr.1
  have hγδ : γ ≤ δ := hr.2.1
  have hp : 2 ≤ p := hr.2.2.1
  have hpmax : p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := hr.2.2.2
  have hγmax := hγδ.trans hδ256
  have hp0 : 0 ≤ p := by linarith only [hp]
  let h := (blockLength κ γ).toNat
  have ⟨hh, hh4, hrange, _, _, _⟩ : (h : ℤ) = blockLength κ γ ∧ 4 ≤ h ∧ p ^ 2 * γ * h ≤ c ^ 2 ∧
      p ^ 2 * γ ≤ 1 ∧ p * Real.sqrt γ ≤ 1 ∧ (p + 5) * γ ≤ 1 :=
    recurrence_blockLength_range hκ.1 hc hc1 hδ256 hr
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hh0 : 0 ≤ blockLength κ γ := by
    rw [← hh]
    exact Int.natCast_nonneg _
  have hrF : (γ, p) ∈ admissibleRange κ (2 * c) δf :=
    ⟨hγ, hγδ.trans ((min_le_right _ _).trans (min_le_left _ _)), hp,
      hpmax.trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) (Real.rpow_nonneg (mul_nonneg hγ.le (Int.cast_nonneg hh0)) _))⟩
  have hrF₂ : (γ, 2 * p) ∈ admissibleRange κ (2 * c) δf :=
    ⟨hγ, hrF.2.1, by linarith only [hp], by linarith only [hpmax]⟩
  have hrD : (γ, p) ∈ admissibleRange κ c δd :=
    ⟨hγ, hγδ.trans ((min_le_right _ _).trans (min_le_right _ _)), hp, hpmax⟩
  have hps : p * Real.sqrt γ ≤ c := by
    apply le_of_sq_le_sq _ hc.le
    rw [mul_pow, Real.sq_sqrt hγ.le]
    exact (le_mul_of_one_le_right (by positivity) hh1).trans hrange
  have hps₂ : 2 * p ≤ γ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← one_div, le_div_iff₀ (Real.sqrt_pos.mpr hγ)]
    nlinarith only [hps, hc2, hcf1]
  have hsmall (K : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ D) : K * (p * Real.sqrt γ) ≤ 1 / 2 :=
    (mul_le_mul hK hps (by positivity) hD.le).trans hcD
  have hi := (hinner γ hγ (hγδ.trans (min_le_left _ _)) M hM hR).2 n e e' he he'
  have hbase := hi.2 p hp (le_trans (by linarith only [hp]) hps₂)
  have hp₂ : 2 ≤ 2 * p := by linarith only [hp]
  have hbase₂ := hi.2 (2 * p) hp₂ hps₂
  let S := (structureFunction M n e e' p (n + 2)).toReal
  let S₂ := (structureFunction M n e e' (2 * p) (n + 2)).toReal
  have hS : 0 < S := ENNReal.toReal_pos hbase.1.ne' hbase.2.1.ne
  have hS₂ : 0 < S₂ := ENNReal.toReal_pos hbase₂.1.ne' hbase₂.2.1.ne
  have hSlo : 1 / 2 ≤ S := by
    have hCiD : Ci ≤ D := by dsimp [D]; linarith only [hCf0, hC, show 0 ≤ 4 * Real.exp 1 * Cd by positivity]
    have hlo := (abs_le.mp hbase.2.2).1
    change -(Ci * p * Real.sqrt γ) ≤ Real.log S at hlo
    rw [mul_assoc] at hlo
    have helo := Real.exp_le_exp.mpr hlo
    rw [Real.exp_log hS] at helo
    exact (show 1 / 2 ≤ Real.exp (-(Ci * (p * Real.sqrt γ))) from
      (by linarith only [Real.add_one_le_exp (-(Ci * (p * Real.sqrt γ))), hsmall Ci hCi0.le hCiD])).trans helo
  have hS₂hi : S₂ ≤ Real.exp (2 * Ci) := by
    rw [← Real.exp_log hS₂, Real.exp_le_exp]
    refine (abs_le.mp hbase₂.2.2).2.trans ?_
    have ht := hps.trans hc1
    change Ci * (2 * p) * Real.sqrt γ ≤ 2 * Ci
    calc
      _ = 2 * Ci * (p * Real.sqrt γ) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  have hτ := AnomalousScaling.tau_properties cstar hcstar γ ⟨hγ, hγmax⟩ M.nu M.nu_pos
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have hτ0 : tau M.nu γ cstar (n + 2) 0 = 0 := by
      have hh := hτ.1 (n + 2) 0 0
      simp only [Int.natCast_zero, add_zero] at hh
      linarith only [hh]
    simp only [Int.natCast_zero, add_zero]
    refine ⟨hbase.1, hbase.2.1, ?_⟩
    change |Real.log (S / S) - growthExponent d p * tau M.nu γ cstar (n + 2) 0| ≤ _
    rw [div_self hS.ne', Real.log_one, hτ0, mul_zero, sub_zero, abs_zero]
    positivity
  let m := n + 2 + (g : ℤ)
  let τ := tau M.nu γ cstar (n + 2) g
  let x := growthExponent d p * τ
  let x₂ := growthExponent d (2 * p) * τ
  have hmg : m - (g : ℤ) = n + 2 := by dsimp [m]; omega
  have hm : n + 2 ≤ m := by dsimp [m]; omega
  have hm' : n + 3 ≤ m := by dsimp [m]; omega
  have hτ0 : 0 ≤ τ := recurrence_tau_nonneg _ _ _ hγ hcstar.1 (n + 2) g
  have hx : 0 ≤ x := mul_nonneg (by unfold growthExponent; positivity) hτ0
  have hx₂ : 0 ≤ x₂ := mul_nonneg (by unfold growthExponent; positivity) hτ0
  have hpg : p ^ 2 * γ * (g : ℝ) ≤ J₀ := by
    have hgr : (g : ℝ) ≤ (J₀ : ℝ) * h := by rw [← hh] at hgh; exact_mod_cast hgh
    calc
      _ ≤ p ^ 2 * γ * ((J₀ : ℝ) * h) := mul_le_mul_of_nonneg_left hgr (by positivity)
      _ = J₀ * (p ^ 2 * γ * h) := by ring
      _ ≤ J₀ * c ^ 2 := mul_le_mul_of_nonneg_left hrange (Nat.cast_nonneg _)
      _ ≤ J₀ := mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hc.le hc1)
  have hx₂hi : x₂ ≤ Real.log 3 * J₀ := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hA₂ := (AnomalousScaling.Range.growth_exponent_bounds hp₂ hd').2.1
    have hA₂' : growthExponent d (2 * p) ≤ p ^ 2 := by
      unfold growthExponent
      nlinarith only [hA₂]
    calc
      _ ≤ p ^ 2 * τ := mul_le_mul_of_nonneg_right hA₂' hτ0
      _ ≤ p ^ 2 * (Real.log 3 * γ * g) := mul_le_mul_of_nonneg_left (hτ.2.1 _ _).2 (by positivity)
      _ = Real.log 3 * (p ^ 2 * γ * (g : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpg (Real.log_nonneg (by norm_num))
  have hpγ : p ^ 2 * γ ≤ p * Real.sqrt γ := by
    calc
      _ = (p * Real.sqrt γ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hγ.le]
      _ = (p * Real.sqrt γ) * (p * Real.sqrt γ) := pow_two _
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (hps.trans hc1)
  have heps : Cf * p ^ 2 * γ ≤ Cf * (p * Real.sqrt γ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpγ hCf0.le
  have hfSmall : Cf * (2 * p) ^ 2 * γ ≤ 1 / 2 := by
    have hCfD : 4 * Cf ≤ D := by
      dsimp [D]; linarith only [hCi0, hC, show 0 ≤ 4 * Real.exp 1 * Cd by positivity]
    calc
      _ = (4 * Cf) * (p ^ 2 * γ) := by ring
      _ ≤ (4 * Cf) * (p * Real.sqrt γ) := mul_le_mul_of_nonneg_left hpγ (by positivity)
      _ ≤ _ := hsmall _ (by positivity) hCfD
  have hfSmall' : Cf * p ^ 2 * γ ≤ 1 / 2 := by
    have hh := mul_nonneg (show 0 ≤ Cf by positivity) (mul_nonneg (sq_nonneg p) hγ.le)
    nlinarith only [hfSmall, hh]
  have hdSmall : 4 * Real.exp 1 * p * (Cd * Real.sqrt γ) ≤ 1 / 2 := by
    have hCdD : 4 * Real.exp 1 * Cd ≤ D := by dsimp [D]; linarith only [hCf0, hCi0, hC]
    calc
      _ = (4 * Real.exp 1 * Cd) * (p * Real.sqrt γ) := by ring
      _ ≤ _ := hsmall _ (by positivity) hCdD
  let s := cellIndex d n (m - 2)
  let : Finite s := (finite_cellIndex d n (m - 2)).to_subtype
  let : Nonempty s := ⟨⟨0, recurrence_zero_mem_cellIndex d _ _⟩⟩
  let Q (y : s) := cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (by simpa only [sub_zero] using y.2)
  let f (ω : ℤ → ShellField d) (y : s) := vecNorm (matVecMul (matTranspose (Q y ω)) e') ^ p
  have hcell (y : s) : Integrable (fun ω ↦ f ω y) M.P.toMeasure ∧
      |(∫ ω, f ω y ∂M.P.toMeasure) - Real.exp x * S| ≤ C * (p * Real.sqrt γ) * (Real.exp x * S) := by
    let z := y.1
    let v := latticePt n z
    let y₀ := latticePt n (0 : Fin d → ℤ)
    have hy₀ : y₀ = 0 := by ext i; simp [y₀, latticePt]
    have hz : z - 0 ∈ cellIndex d n (m - 2) := by simpa only [sub_zero] using y.2
    let hV := (blk_cell_geometry hm' hz).2
    let T := freshMatrix M y₀ m g (cube v n) hV
    let U := innerMatrix M.nu_pos (n + 2) v
    let η ω := matVecMul (matTranspose (U ω)) e'
    let ζ ω := matVecMul (matTranspose (1 + T ω)) (η ω)
    let R ω := Q y ω - U ω * (1 + T ω)
    let Δ ω := matVecMul (matTranspose (R ω)) e'
    have hQE (ω) : matVecMul (matTranspose (Q y ω)) e' = ζ ω + Δ ω := by
      change (Q y ω).transpose.mulVec e' =
        (1 + T ω).transpose.mulVec ((U ω).transpose.mulVec e') +
          (Q y ω - U ω * (1 + T ω)).transpose.mulVec e'
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Matrix.add_mulVec,
        ← Matrix.transpose_add]
      congr 2
      abel
    have hBm (q : ℝ) (hq : 2 ≤ q) (hqr : q ≤ 16 * p) :
        eLpNorm (fun ω ↦ matrixOperatorNorm (R ω)) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (Cd * Real.sqrt (q * γ)) :=
      hdefect γ p hrD M hM hR n g hg hgh 0 z hz q (by linarith only [hq]) hqr
    have ht1 := hfresh γ p hrF M hM hR m y₀ g hg hgh
    have ht2 := hfresh γ (2 * p) hrF₂ M hM hR m y₀ g hg hgh
    have hTm := (ht1.1 _ hV).1
    have hTma : AEMeasurable T M.P.toMeasure :=
      recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ) hTm
    have hTml : Measurable[sigmaIoc M (n + 2) m] T := by
      change Measurable[sigmaIoc M (m - (g : ℤ)) m] T at hTm
      rwa [hmg] at hTm
    have hUm : Measurable U := AnomalousScaling.Fresh.measurable_innerMatrix _ _ _
    have hUl : Measurable[sigmaLE M (n + 2) (cube v (n + 2))] U := by
      let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M (n + 2) (cube v (n + 2))
      refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
      exact measurable_innerMatrix_of M.nu_pos _ _
        (fun _ hw a b ↦ blk_measurable_coeffField_closure M M.nu _ hw a b) i j
    have hηc : Continuous (fun A : Mat d ↦ matVecMul (matTranspose A) e') := by
      unfold matVecMul matTranspose
      fun_prop
    have hη : Measurable η := hηc.measurable.comp hUm
    have hindT : Indep (MeasurableSpace.comap T inferInstance) (sigmaLE M (n + 2) Set.univ) M.P.toMeasure :=
      indep_of_indep_of_le_left (indep_of_indep_of_le_right
        (blk_indep_shellSigma M (S := Set.Ioc (n + 2) m) (T := Set.Iic (n + 2))
          (Set.Iic_disjoint_Ioc le_rfl).symm)
        (blk_sigmaLE_le_shellSigma M (n + 2) Set.univ)) hTml.comap_le
    have hind : IndepFun η T M.P.toMeasure :=
      (recurrence_indepFun_sigmaLE hindT (hηc.measurable.comp hUl)).symm
    have hEq : sideCube v ((3 : ℝ) ^ n) = cube v n := by
      ext w
      rw [mem_cube_iff_norm_sub_lt, pi_norm_lt_iff (by positivity)]
      simp only [sideCube, Set.mem_ofPred, Real.norm_eq_abs, Pi.sub_apply]
    have hsub : cube v n ⊆ cube y₀ (m - 2) := by
      rw [hy₀]
      simpa only [zero_add, v, z, latticePt] using cube_add_cell_subset (0 : Vec d) (by dsimp [m]; omega : n ≤ m - 2) y.2
    have hs : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (m - (g : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hcub := hEq.symm ▸ hV
    have hcongr (D' : Set (Vec d)) (heq : D' = cube v n)
        (hD' : MeasurableSet D' ∧ D' ⊆ cube y₀ m ∧ 0 < volume D') :
        freshMatrix M y₀ m g D' hD' = T := by
      subst D'
      rfl
    have hTf := hcongr _ hEq hcub
    have hfix := (ht1.2 v _ (by positivity) hs (hEq.symm ▸ hsub) hcub).2
    have hfix₂ := (ht2.2 v _ (by positivity) hs (hEq.symm ▸ hsub) hcub).2
    have hbasey := firstScales_child_moment M hd ⟨hγ, hγmax⟩ hcstar hM hR n he he' hp z hbase.2.1
    have hbasey₂ := firstScales_child_moment M hd ⟨hγ, hγmax⟩ hcstar hM hR n he he' hp₂ z hbase₂.2.1
    have hF := recurrence_fresh_moment_transfer (show 0 < p by linarith only [hp])
      (hfSmall'.trans_lt (lt_of_lt_of_le (by norm_num) (Real.one_le_exp hx)))
      hη.aemeasurable hTma hind hbasey.1 (by simpa only [hTf, hmg] using hfix)
    have hF₂ := recurrence_fresh_moment_transfer (show 0 < 2 * p by linarith only [hp])
      (hfSmall.trans_lt (lt_of_lt_of_le (by norm_num) (Real.one_le_exp hx₂)))
      hη.aemeasurable hTma hind hbasey₂.1 (by simpa only [hTf, hmg] using hfix₂)
    have hζ₂ : (∫⁻ ω, ENNReal.ofReal (vecNorm (ζ ω) ^ (2 * p)) ∂M.P.toMeasure) ≤ ENNReal.ofReal A := by
      have hFn : ∀ᵐ ω ∂M.P.toMeasure, 0 ≤ vecNorm (ζ ω) ^ (2 * p) :=
        ae_of_all _ fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
      rw [← ofReal_integral_eq_lintegral_ofReal hF₂.1 hFn]
      apply ENNReal.ofReal_le_ofReal
      have hh' := (abs_le.mp hF₂.2).2
      change (∫ ω, vecNorm (ζ ω) ^ (2 * p) ∂M.P.toMeasure) -
        Real.exp x₂ * (∫ ω, vecNorm (η ω) ^ (2 * p) ∂M.P.toMeasure) ≤
          Cf * (2 * p) ^ 2 * γ * (∫ ω, vecNorm (η ω) ^ (2 * p) ∂M.P.toMeasure) at hh'
      rw [hbasey₂.2] at hh'
      calc
        _ ≤ (Real.exp x₂ + Cf * (2 * p) ^ 2 * γ) * S₂ := by linarith only [hh']
        _ ≤ A := mul_le_mul (add_le_add (Real.exp_le_exp.mpr hx₂hi) (hfSmall.trans (by norm_num)))
          hS₂hi hS₂.le (by positivity)
    have h1T : AEMeasurable (fun ω ↦ 1 + T ω) M.P.toMeasure := by
      refine AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ ?_
      exact ((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hTma).const_add _
    have hQm : Measurable (Q y) := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      measurable_cellMatrix M.nu_pos hm _ i j
    have hRm := recurrence_aemeasurable_matSub hQm.aemeasurable
      (recurrence_aemeasurable_matMul hUm.aemeasurable h1T)
    let X ω : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (ζ ω)
    let Y ω : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Δ ω)
    have hX : AEStronglyMeasurable X M.P.toMeasure := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
      |>.comp_aemeasurable (recurrence_aemeasurable_transposeMul h1T hη.aemeasurable)
      |>.aestronglyMeasurable
    have hY : AEStronglyMeasurable Y M.P.toMeasure := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
      |>.comp_aemeasurable (hηc.measurable.comp_aemeasurable hRm) |>.aestronglyMeasurable
    have hYq (q : ℝ) (hq : 2 ≤ q) (hqmax : q ≤ 16 * p) :
        eLpNorm (fun ω ↦ ‖Y ω‖) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (Cd * Real.sqrt γ * Real.sqrt q) := by
      have hYle (ω) : ‖Y ω‖ ≤ matrixOperatorNorm (R ω) := by
        change vecNorm (matVecMul (matTranspose (R ω)) e') ≤ _
        simpa only [matrixOperatorNorm_matTranspose, he', mul_one] using
          vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose (R ω)) e'
      rw [mul_assoc, mul_comm (Real.sqrt γ), ← Real.sqrt_mul (show 0 ≤ q by linarith only [hq])]
      exact (eLpNorm_mono_ae_real hY.norm (ae_of_all _ fun ω ↦
        (Real.norm_of_nonneg (norm_nonneg (Y ω))).trans_le (hYle ω))).trans (hBm q hq hqmax)
    have heY (ω) : ‖X ω + Y ω‖ = vecNorm (matVecMul (matTranspose (Q y ω)) e') := by
      rw [hQE]
      rfl
    obtain ⟨hf, herr⟩ := firstScales_integral_defect hp (by positivity : 0 ≤ Cd * Real.sqrt γ) hA
      hdSmall hX hY hF.1 hζ₂ hYq
    simp_rw [heY] at hf herr
    refine ⟨hf, ?_⟩
    have hFE := hF.2
    change |(∫ ω, vecNorm (ζ ω) ^ p ∂M.P.toMeasure) -
      Real.exp x * (∫ ω, vecNorm (η ω) ^ p ∂M.P.toMeasure)| ≤
        Cf * p ^ 2 * γ * (∫ ω, vecNorm (η ω) ^ p ∂M.P.toMeasure) at hFE
    rw [hbasey.2] at hFE
    have hlead : 1 / 2 ≤ Real.exp x * S := hSlo.trans (le_mul_of_one_le_left hS.le (Real.one_le_exp hx))
    have hFE' : Cf * p ^ 2 * γ * S ≤ Cf * (p * Real.sqrt γ) * (Real.exp x * S) :=
      mul_le_mul heps (le_mul_of_one_le_left hS.le (Real.one_le_exp hx)) hS.le (by positivity)
    have hdE : 4 * Real.exp 1 * Real.sqrt (1 + A) * p * (Cd * Real.sqrt γ) ≤
        (2 * B) * (p * Real.sqrt γ) * (Real.exp x * S) := by
      calc
        _ = B * (p * Real.sqrt γ) := by dsimp [B]; ring
        _ = (2 * B) * (p * Real.sqrt γ) * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlead (by positivity)
    change |(∫ ω, vecNorm (matVecMul (matTranspose (Q y ω)) e') ^ p ∂M.P.toMeasure) -
      Real.exp x * S| ≤ _
    exact (abs_sub_le _ (∫ ω, vecNorm (ζ ω) ^ p ∂M.P.toMeasure) _).trans
      ((add_le_add (herr.trans hdE) (hFE.trans hFE')).trans_eq (by dsimp [C]; ring))
  obtain ⟨t, ht0, hterr, ht⟩ := firstScales_average_moments (s := s)
    (a := Real.exp x * S) (b := C * (p * Real.sqrt γ) * (Real.exp x * S))
    (fun y ↦ (hcell y).1) (fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (fun y ↦ (hcell y).2)
  have hSm := (AnomalousScaling.haar_stationarity d hd cstar hcstar γ ⟨hγ, hγmax⟩ M hM hR n e e' he he').1 p hp m hm
  change structureFunction M n e e' p m = ∫⁻ ω, ENNReal.ofReal (cellAvg s (f ω)) ∂M.P.toMeasure at hSm
  rw [ht] at hSm
  obtain ⟨htpos, hlog⟩ := firstScales_log_bound hS
    (hsmall C (zero_le_one.trans hC) (by
      dsimp only [D]
      exact le_add_of_nonneg_left (by positivity))) hterr
  change 0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
    |Real.log ((structureFunction M n e e' p m).toReal / S) - x| ≤ _
  rw [hSm, ENNReal.toReal_ofReal ht0]
  exact ⟨ENNReal.ofReal_pos.mpr htpos, ENNReal.ofReal_lt_top, hlog.trans_eq (by ring)⟩

end
end AnomalousScaling.Provider
