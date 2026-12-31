module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Exponents.Conventions.Face
import IntermittentField.Exponents.Conventions.Frob.Zero
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Conventions.Step.Mono
import IntermittentField.Exponents.Maximal.Moment
import IntermittentField.Exponents.Oscillation.Fatou
import IntermittentField.Exponents.Oscillation.Fixed
import IntermittentField.Exponents.Oscillation.Limit
import IntermittentField.Exponents.Oscillation.Pow

/-!
# Lemma 8.5, Step 1 for depths `≥ k + 5` on compact subsets (08:178-180)

The windows are `(Id, x, -(k+3))` and the cells those meeting `W ⊆ {|x|_∞ ≤ 1/2 - 3^{-k}/54}`; `k = 0` gives the
depths `≥ 5` on `½D` (`exosc_fixed_ge5`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- Pointwise: the `p`-th power of the column norm is bounded by the sum over the observation vectors `e_a`. -/
theorem exosc_pointwise [NeZero d] {p : ℝ} (hp : 1 ≤ p) (Y : Set (Fin d → ℤ)) (hY : Y.Finite) (c : ℝ) (hc : 0 ≤ c)
    (B : (Fin d → ℤ) → Mat d) (ξ : Vec d) :
    ENNReal.ofReal (∑ᶠ y ∈ Y, c * vecNorm (matVecMul (B y) ξ) ^ p) ≤
      ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ a : Fin d,
        ENNReal.ofReal (∑ᶠ y ∈ Y, c * |vecDot (Pi.single a 1) (matVecMul (B y) ξ)| ^ p) := by
  have hd : (0 : ℝ) ≤ (d : ℝ) ^ (p - 1) := by positivity
  have hnn : ∀ a : Fin d, 0 ≤ ∑ᶠ y ∈ Y, c * |vecDot (Pi.single a 1) (matVecMul (B y) ξ)| ^ p := fun a ↦
    finsum_nonneg fun y ↦ finsum_nonneg fun _ ↦ by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hnn a, ← ENNReal.ofReal_mul hd]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [finsum_mem_eq_finite_toFinset_sum _ hY]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have h := exosc_vecNorm_rpow_le (matVecMul (B y) ξ) hp
  have hv : ∀ a : Fin d, vecDot (Pi.single a 1) (matVecMul (B y) ξ) = matVecMul (B y) ξ a := fun a ↦ by
    simp [vecDot, Pi.single_apply]
  simp only [hv, ← Finset.mul_sum]
  calc c * vecNorm (matVecMul (B y) ξ) ^ p ≤ c * ((d : ℝ) ^ (p - 1) * ∑ a, |matVecMul (B y) ξ a| ^ p) := by gcongr
    _ = _ := by simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- (e.ex.fixed) at the depths `t + k + 5`, for the cells meeting `W ⊆ {|x|_∞ ≤ 1/2 - 3^{-k}/54}`. -/
theorem exosc_fixed_deep (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ t : ℕ,
      ∀ W : Set (Vec d), W ⊆ Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-(k : ℤ)) / 54) →
        ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-((t : ℤ) + (k + 5))) 0 |
            (cube (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ∩ W).Nonempty},
          (3 : ℝ) ^ (-(((t : ℤ) + (k + 5)) * d : ℤ)) *
            vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ω) ξ) ^ p)
          ∂M.P.toMeasure ≤ ENNReal.ofReal C * inviscidStructureFn M e' p ((t : ℤ) + (k + 5)) (by omega) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨CM, hCM, Cδ₀, hCδ₀, H2⟩ := exmax_M2 d hd (cstar := cstar) (κ := κ) ⟨hcstar.1, hcstar.2⟩ ⟨hκ.1, hκ.2⟩
  obtain ⟨c, hc, γ₀, hγ₀, H2⟩ := H2 Cδ₀ le_rfl
  obtain ⟨γ1, h1, HL⟩ := exconv_limit d hd cstar hcstar
  obtain ⟨γ2, h2, HF⟩ := exconv_frob_zero d hd cstar hcstar
  obtain ⟨γ3, h3, HM⟩ := exconv_inviscidStructureFn_mono d hd cstar hcstar
  obtain ⟨γ4, h4, HT⟩ := exosc_ae_tendsto_gen d hd cstar hcstar
  refine ⟨min γ₀ (min (min γ1 γ2) (min γ3 γ4)), c, lt_min hγ₀.1 (lt_min (lt_min h1 h2) (lt_min h3 h4)),
    hc.1, fun γ hγ hle p hp hpc k ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hle0, ⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  have hrange : (γ, p) ∈ admissibleRange κ c γ₀ := ⟨hγ, hle0, hp, hpc⟩
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hCM0 : 0 < CM := by linarith
  -- the window indices `|m_i| ≤ N`, with `2 N + 9 = 3^{k+5}`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * N + 9 = 3 ^ (k + 5) := by
    obtain ⟨h, hh⟩ : Odd (3 ^ (k + 5)) := Odd.pow (by decide)
    have : 3 ^ 5 ≤ 3 ^ (k + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨h - 4, by omega⟩
  have hNr : (N : ℝ) / 3 ^ (k + 5) = 1 / 2 - (3 : ℝ) ^ (-(k : ℤ)) / 54 := by
    have h : 2 * (N : ℝ) + 9 = 3 ^ (k + 5) := by exact_mod_cast hN
    rw [zpow_neg, zpow_natCast, div_eq_iff (by positivity), pow_add]
    rw [pow_add] at h
    field_simp
    linarith
  set K : ℝ := (2 * N + 1) ^ d * ((3 : ℝ) ^ (k + 3) * Real.sqrt d) ^ p * CM ^ p with hK
  have hK0 : 0 < K := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  refine ⟨(d : ℝ) ^ (p - 1) * ((d : ℝ) * K * (d : ℝ) ^ (p / 2)), by positivity, fun M hM hrot e' ξ he' hξ t W hW ↦ ?_⟩
  replace hW : W ⊆ Metric.closedBall 0 ((N : ℝ) / 3 ^ (k + 5)) := by rwa [hNr]
  set n : ℤ := -((t : ℤ) + (k + 5)) with hn
  set Y := {y ∈ cellIndex d (-((t : ℤ) + (k + 5))) 0 |
    (cube (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ∩ W).Nonempty} with hY
  set c0 : ℝ := (3 : ℝ) ^ (-(((t : ℤ) + (k + 5)) * d : ℤ)) with hc0
  let F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0)
  let ν : ℕ → {v : ℝ // 0 < v} := fun j ↦ ⟨1 / ((j : ℝ) + 1), by positivity⟩
  have hseq : Tendsto ν atTop F :=
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k ↦ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))⟩)
  have hh1 : 0 < (blockLength κ γ : ℝ) := by
    have hγ1 : γ < 1 := lt_of_le_of_lt hle0 (lt_of_le_of_lt hγ₀.2 (by norm_num))
    have : 0 < κ * |Real.logb 3 γ| := by
      have := Real.logb_neg (b := 3) (by norm_num) hγ hγ1
      have : 0 < |Real.logb 3 γ| := abs_pos.2 this.ne
      have : 0 < κ := by linarith [hκ.1]
      positivity
    exact_mod_cast Int.ceil_pos.2 this
  have hmol : ∀ᶠ j in atTop, molecularRatio (ν j).1 γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ := by
    have hc : Continuous fun x : ℝ ↦ molecularRatio x γ cstar (n + 2) := by unfold molecularRatio; fun_prop
    have h0 : molecularRatio 0 γ cstar (n + 2) = 0 := by simp [molecularRatio]
    have hv : Tendsto (fun j ↦ (ν j).1) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have := (hc.tendsto 0).comp hv
    rw [h0] at this
    exact (this.eventually (gt_mem_nhds (by positivity))).mono fun j hj ↦ hj.le
  let Mj : ℕ → ABKModel d := fun j ↦ { M with nu := (ν j).1, nu_pos := (ν j).2 }
  have hea : ∀ a : Fin d, vecNorm (Pi.single a (1 : ℝ) : Vec d) = 1 := fun a ↦ by
    simp [vecNorm]
  have hea0 : ∀ a : Fin d, (Pi.single a (1 : ℝ) : Vec d) ≠ 0 := fun a h ↦ by
    have := hea a; rw [h] at this; simp [vecNorm] at this
  have hle : ∀ᶠ j in atTop, ∫⁻ ω, ∑ a : Fin d, ENNReal.ofReal (∑ᶠ y ∈ Y, c0 *
      |vecDot (Pi.single a 1) (matVecMul (cubeMatrix (ν j).2 0 0 (cube (latticePt (-((t : ℤ) + (k + 5))) y)
        (-((t : ℤ) + (k + 5)))) ω) ξ)| ^ p) ∂M.P.toMeasure ≤
      ∑ a : Fin d, ENNReal.ofReal ((2 * N + 1) ^ d * ((3 : ℝ) ^ (k + 3) * Real.sqrt d) ^ p * (CM ^ p)) *
        structureFn (Mj j) (Pi.single a 1) p (-((k : ℤ) + 3)) n (by omega) := by
    refine hmol.mono fun j hj ↦ ?_
    rw [lintegral_finsetSum' _ fun a _ ↦ ?_]
    · refine Finset.sum_le_sum fun a _ ↦ ?_
      have := exosc_cells_nu_gen (Mj j) Cδ₀ (CM ^ p) t k N hN.le hW (hea0 a) hp0 hξ
        (structureFn (Mj j) (Pi.single a 1) p (-((k : ℤ) + 3)) n (by omega)) fun m hm ↦
        H2 hrange (Mj j) hM hrot n hj (Pi.single a 1) (hea a) (exoscWindowAt k m)
          (by change n + 2 ≤ -((k : ℤ) + 3); omega) 0 (by change -((k : ℤ) + 3) ≤ 0; omega)
      exact this
    · exact ENNReal.measurable_ofReal.comp_aemeasurable (exosc_aemeasurable_sum_gen (Mj j) (k := (t : ℤ) + (k + 5))
        (by omega) W (Pi.single a 1) ξ hp0.le c0)
  have hk : (0 : ℤ) ≤ (t : ℤ) + (k + 5) := by omega
  have hlim : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun j ↦ ∑ a : Fin d, ENNReal.ofReal (∑ᶠ y ∈ Y, c0 *
      |vecDot (Pi.single a 1) (matVecMul (cubeMatrix (ν j).2 0 0 (cube (latticePt (-((t : ℤ) + (k + 5))) y)
        (-((t : ℤ) + (k + 5)))) ω) ξ)| ^ p)) atTop
      (𝓝 (∑ a : Fin d, ENNReal.ofReal (∑ᶠ y ∈ Y, c0 *
        |vecDot (Pi.single a 1) (matVecMul (inviscidCellMatrix 0 (latticePt (-((t : ℤ) + (k + 5))) y)
          (-((t : ℤ) + (k + 5))) ω) ξ)| ^ p))) := by
    have := ae_all_iff.2 fun a : Fin d ↦ HT γ hγ hle4 M hM hrot ((t : ℤ) + (k + 5)) hk W (Pi.single a 1) ξ hp0 c0
    filter_upwards [this] with ω hω
    refine tendsto_finsetSum _ fun a _ ↦ ?_
    exact (ENNReal.tendsto_ofReal (hω a)).comp hseq
  have hS : ∀ a : Fin d, Tendsto (fun j ↦ ENNReal.ofReal ((2 * N + 1) ^ d * ((3 : ℝ) ^ (k + 3) * Real.sqrt d) ^ p * (CM ^ p)) *
        structureFn (Mj j) (Pi.single a 1) p (-((k : ℤ) + 3)) n (by omega)) atTop
      (𝓝 (ENNReal.ofReal ((2 * N + 1) ^ d * ((3 : ℝ) ^ (k + 3) * Real.sqrt d) ^ p * (CM ^ p)) *
        inviscidStructureFn M (Pi.single a 1) p (-((k : ℤ) + 3) - n) (by omega))) := fun a ↦
    ENNReal.Tendsto.const_mul ((HL γ hγ hle1 M hM hrot (Pi.single a 1) (hea a) p hp (-((k : ℤ) + 3)) n (by omega)).comp hseq)
      (Or.inr ENNReal.ofReal_ne_top)
  have hfat := exosc_fatou (μ := M.P.toMeasure)
    (f := fun j ω ↦ ∑ a : Fin d, ENNReal.ofReal (∑ᶠ y ∈ Y, c0 *
      |vecDot (Pi.single a 1) (matVecMul (cubeMatrix (ν j).2 0 0 (cube (latticePt (-((t : ℤ) + (k + 5))) y)
        (-((t : ℤ) + (k + 5)))) ω) ξ)| ^ p))
    (fun j ↦ Finset.aemeasurable_fun_sum _ fun a _ ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (exosc_aemeasurable_sum_gen (Mj j) (k := (t : ℤ) + (k + 5)) hk W (Pi.single a 1) ξ hp0.le c0))
    hlim (tendsto_finsetSum _ fun a _ ↦ hS a) hle
  have hcongr : ∀ (N N' : ℤ) (h : N = N') (hN : 2 ≤ N) (hN' : 2 ≤ N'),
      inviscidStructureFn M e' p N hN = inviscidStructureFn M e' p N' hN' := by
    rintro N N' rfl _ _
    rfl
  have hmono : ∀ (j : ℕ) (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' p N hN ≤
      inviscidStructureFn M e' p (N + j) (by omega) := by
    intro j
    induction j with
    | zero => intro N hN; exact (hcongr N (N + ((0 : ℕ) : ℤ)) (by simp) hN _).le
    | succ j ih =>
      intro N hN
      refine (HM γ hγ hle3 M hM hrot e' he' p hp N hN).trans ((ih (N + 1) (by omega)).trans
        (hcongr _ _ (by push_cast; ring) _ _).le)
  have hinv : ∀ a : Fin d, inviscidStructureFn M (Pi.single a 1) p (-((k : ℤ) + 3) - n) (by omega) ≤
      ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p (-((k : ℤ) + 3) - n) (by omega) := fun a ↦
    ((HF γ hγ hle2 M hM hrot e' (Pi.single a 1) he' (hea a) p hp (-((k : ℤ) + 3)) n (by omega)).1).trans
      (HF γ hγ hle2 M hM hrot e' (Pi.single a 1) he' (hea a) p hp (-((k : ℤ) + 3)) n (by omega)).2
  have hYf : Y.Finite := exosc_finite_cellsIn ((t : ℤ) + (k + 5)) W
  have hc00 : 0 ≤ c0 := by positivity
  have hS5 : inviscidStructureFn M e' p (-((k : ℤ) + 3) - n) (by omega) ≤ inviscidStructureFn M e' p ((t : ℤ) + (k + 5)) (by omega) :=
    (hmono (k + 3) (-((k : ℤ) + 3) - n) (by omega)).trans (hcongr _ _ (by omega) _ _).le
  calc ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ Y, c0 * vecNorm (matVecMul (inviscidCellMatrix 0
          (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ω) ξ) ^ p) ∂M.P.toMeasure
      ≤ ∫⁻ ω, ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ a : Fin d, ENNReal.ofReal (∑ᶠ y ∈ Y, c0 *
          |vecDot (Pi.single a 1) (matVecMul (inviscidCellMatrix 0 (latticePt (-((t : ℤ) + (k + 5))) y)
            (-((t : ℤ) + (k + 5))) ω) ξ)| ^ p) ∂M.P.toMeasure :=
        lintegral_mono fun ω ↦ exosc_pointwise hp1 Y hYf c0 hc00
          (fun y ↦ inviscidCellMatrix 0 (latticePt (-((t : ℤ) + (k + 5))) y) (-((t : ℤ) + (k + 5))) ω) ξ
    _ = ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∫⁻ ω, ∑ a : Fin d, ENNReal.ofReal (∑ᶠ y ∈ Y, c0 *
          |vecDot (Pi.single a 1) (matVecMul (inviscidCellMatrix 0 (latticePt (-((t : ℤ) + (k + 5))) y)
            (-((t : ℤ) + (k + 5))) ω) ξ)| ^ p) ∂M.P.toMeasure :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ a : Fin d, ENNReal.ofReal K *
          inviscidStructureFn M (Pi.single a 1) p (-((k : ℤ) + 3) - n) (by omega) := by gcongr
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ (p - 1)) * ∑ _a : Fin d, ENNReal.ofReal K *
          (ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * inviscidStructureFn M e' p ((t : ℤ) + (k + 5)) (by omega)) := by
        gcongr with a
        exact (hinv a).trans (by gcongr)
    _ = ENNReal.ofReal ((d : ℝ) ^ (p - 1) * ((d : ℝ) * K * (d : ℝ) ^ (p / 2))) *
          inviscidStructureFn M e' p ((t : ℤ) + (k + 5)) (by omega) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (show 0 ≤ (d : ℝ) ^ (p - 1) by positivity),
          ENNReal.ofReal_mul (show 0 ≤ (d : ℝ) * K by positivity),
          ENNReal.ofReal_mul (show 0 ≤ (d : ℝ) by positivity), ENNReal.ofReal_natCast, mul_assoc,
          mul_assoc, mul_assoc]

/-- (e.ex.fixed) for `k = t + 5 ≥ 5`. -/
theorem exosc_fixed_ge5 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ t : ℕ,
        ∫⁻ ω, ENNReal.ofReal (∑ᶠ y ∈ {y ∈ cellIndex d (-((t : ℤ) + 5)) 0 |
            (cube (latticePt (-((t : ℤ) + 5)) y) (-((t : ℤ) + 5)) ∩ Metric.ball (0 : Vec d) (1 / 4)).Nonempty},
          (3 : ℝ) ^ (-(((t : ℤ) + 5) * d : ℤ)) *
            vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-((t : ℤ) + 5)) y) (-((t : ℤ) + 5)) ω) ξ) ^ p)
          ∂M.P.toMeasure ≤ ENNReal.ofReal C * inviscidStructureFn M e' p ((t : ℤ) + 5) (by omega) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γB, crg, hγB, hcrg, H⟩ := exosc_fixed_deep d hd cstar hcstar κ hκ
  refine ⟨γB, crg, hγB, hcrg, fun γ hγ hle p hp hpc ↦ ?_⟩
  obtain ⟨C, hC, H'⟩ := H γ hγ hle p hp hpc 0
  refine ⟨C, hC, fun M hM hrot e' ξ he' hξ t ↦ ?_⟩
  have h := H' M hM hrot e' ξ he' hξ t (Metric.ball 0 (1 / 4))
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))
  simp only [Nat.cast_zero, zero_add] at h
  exact h

end IntermittentField
