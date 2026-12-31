module

public import AZCondensed.Slopes.Tilt.Quadratic
public import AZCondensed.Slopes.Tilt.Envelope
public import AZCondensed.Frozen.Defs.observationMoment
import AZCondensed.Prelim.Grid.Partition
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Bounding the quadratic and linear Taylor contributions. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

theorem tilt_latticeAverage_mono {n k : ℤ} (hnk : n ≤ k)
    (z : Vec d) {f g : Vec d → ℝ} (h : ∀ x, f x ≤ g x) :
    latticeAverage z n k f ≤ latticeAverage z n k g := by
  classical
  have hc := AZCondensed.Prelim.ncard_cellIndex (d := d) hnk
  have hf : (cellIndex d n k).Finite := Set.finite_of_ncard_pos (by rw [hc]; positivity)
  let : Fintype (cellIndex d n k) := hf.fintype
  simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ ↦ h _) (by positivity)

theorem tilt_latticeAverage_const_mul (z : Vec d) (n k : ℤ)
    (b : ℝ) (f : Vec d → ℝ) :
    latticeAverage z n k (fun x ↦ b * f x) = b * latticeAverage z n k f := by
  rw [latticeAverage, latticeAverage, ← mul_finsum_mem
    (fun j : Fin d → ℤ ↦ f (z + (3 : ℝ) ^ n • fun i ↦ (j i : ℝ))) b, mul_div_assoc]

private theorem tilt_quadratic_pointwise {γ p C₀ : ℝ} (hC₀ : 256 ≤ C₀)
    (hγ : 0 < γ) (hγ' : γ ≤ C₀⁻¹) (hp : 2 ≤ p)
    (hrange : p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹)
    {a Y : ℝ} (ha : 0 ≤ a) (hY : 0 ≤ Y) :
    (a + Y) ^ (p - 2) * Y ^ 2 ≤
      64 * γ * (a + Y / (2 * p * Real.sqrt γ)) ^ p := by
  have h := rpow_inflated_norm_ge hC₀ hγ hγ' hp hrange ha hY
  have hs : 0 < 8 * Real.sqrt γ := by positivity
  have hmul := (div_le_iff₀ hs).1 h
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Y * (a + Y) ^ (p / 2 - 1)) hmul 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hγ.le,
    ← Real.rpow_natCast (_ ^ (p / 2 - 1)) 2,
    ← Real.rpow_mul (add_nonneg ha hY), Nat.cast_ofNat, show (p / 2 - 1) * (2 : ℝ) = p - 2 by ring,
    ← Real.rpow_natCast (_ ^ (p / 2)) 2,
    ← Real.rpow_mul (by positivity : 0 ≤ a + Y / (2 * p * Real.sqrt γ)),
    Nat.cast_ofNat, show p / 2 * (2 : ℝ) = p by ring] at hsq
  nlinarith only [hsq]

/-- Equation (8.27). The quadratic contribution is bounded by the inflated top moment, hence by a
constant times γ times the fine observation moment. The input is the top-moment estimate of the
proof of Proposition 8.3, specialized to the first triple. -/
theorem quadratic_taylor_moment_of_inputs (C : ℝ) (hC : 0 ≤ C) :
    ∃ C' : ℝ, 0 < C' ∧
    ∀ (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
      (γ p C₀ : ℝ), 256 ≤ C₀ → 0 < γ → γ ≤ C₀⁻¹ → 2 ≤ p →
      p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹ →
    ∀ (m L c : ℤ), n + 2 ≤ c → c ≤ L →
    ∀ z : Vec d,
    let a := fun ω z' y ↦ vecNorm (topObservationA M n e' obs m L c z z' y ω)
    let Y := fun ω z' y ↦ topRemainderY M n e' obs m L c z z' y ω
    let fine := observationMoment M n e' obs p c 0
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z (c - 2) (L - 2) fun z' ↦
      latticeAverage z' n (c - 2) fun y ↦
        (a ω z' y + Y ω z' y / (2 * p * Real.sqrt γ)) ^ p) ∂M.P.toMeasure) ≤
      ENNReal.ofReal C * fine →
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z (c - 2) (L - 2) fun z' ↦
      latticeAverage z' n (c - 2) fun y ↦
        (a ω z' y + Y ω z' y) ^ (p - 2) * Y ω z' y ^ 2) ∂M.P.toMeasure) ≤
      ENNReal.ofReal (C' * γ) * fine := by
  refine ⟨64 * C + 1, by linarith, ?_⟩
  intro M n e' obs γ p C₀ hC₀ hγ hγ' hp hrange m L c hnc hcL z a Y fine htop
  let F := fun ω ↦ latticeAverage z (c - 2) (L - 2) fun z' ↦
    latticeAverage z' n (c - 2) fun y ↦
      (a ω z' y + Y ω z' y / (2 * p * Real.sqrt γ)) ^ p
  let G := fun ω ↦ latticeAverage z (c - 2) (L - 2) fun z' ↦
    latticeAverage z' n (c - 2) fun y ↦
      (a ω z' y + Y ω z' y) ^ (p - 2) * Y ω z' y ^ 2
  have hFG (ω : ℤ → ShellField d) : G ω ≤ 64 * γ * F ω := by
    dsimp only [G, F]
    rw [← tilt_latticeAverage_const_mul]
    apply tilt_latticeAverage_mono (by omega)
    intro z'
    rw [← tilt_latticeAverage_const_mul]
    apply tilt_latticeAverage_mono (by omega)
    intro y
    exact tilt_quadratic_pointwise hC₀ hγ hγ' hp hrange
      (vecNorm_nonneg _) (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
  change (∫⁻ ω, ENNReal.ofReal (G ω) ∂M.P.toMeasure) ≤ _
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (64 * γ) * ENNReal.ofReal (F ω) ∂M.P.toMeasure := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal (G ω) ≤ ENNReal.ofReal (64 * γ) * ENNReal.ofReal (F ω)
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 64 * γ)]
      exact ENNReal.ofReal_le_ofReal (hFG ω)
    _ = ENNReal.ofReal (64 * γ) * ∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (64 * γ) * (ENNReal.ofReal C * fine) := by gcongr
    _ = ENNReal.ofReal (64 * C * γ) * fine := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 64 * γ)]
      congr 2
      ring
    _ ≤ _ := by gcongr; nlinarith

theorem tilt_latticeAverage_add {n k : ℤ} (hnk : n ≤ k)
    (z : Vec d) (f g : Vec d → ℝ) :
    latticeAverage z n k (fun x ↦ f x + g x) = latticeAverage z n k f + latticeAverage z n k g := by
  classical
  have hc := Prelim.ncard_cellIndex (d := d) hnk
  let : Fintype (cellIndex d n k) :=
    (Set.finite_of_ncard_pos (show 0 < (cellIndex d n k).ncard by rw [hc]; positivity)).fintype
  simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
    Finset.sum_add_distrib, add_div]

theorem tilt_latticeAverage_nonneg {n k : ℤ} (hnk : n ≤ k)
    (z : Vec d) {f : Vec d → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ latticeAverage z n k f := by
  have hzero : latticeAverage z n k (fun _ ↦ 0) = 0 := by
    simp only [latticeAverage, finsum_zero, zero_div]
  simpa only [hzero] using tilt_latticeAverage_mono hnk z (f := fun _ ↦ 0) hf

theorem tilt_latticeAverage_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℤ} (hnk : n ≤ k) (z : Vec d) {f : Ω → Vec d → ℝ}
    (hf : ∀ i ∈ cellIndex d n k,
      AEMeasurable (fun ω ↦ f ω (z + (3 : ℝ) ^ n • fun j ↦ (i j : ℝ))) μ) :
    AEMeasurable (fun ω ↦ latticeAverage z n k (f ω)) μ := by
  classical
  have hc := Prelim.ncard_cellIndex (d := d) hnk
  let : Fintype (cellIndex d n k) :=
    (Set.finite_of_ncard_pos (show 0 < (cellIndex d n k).ncard by rw [hc]; positivity)).fintype
  simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
  let u (i : cellIndex d n k) (ω : Ω) :=
    f ω (z + (3 : ℝ) ^ n • fun j ↦ (i.val j : ℝ))
  have he : (fun ω ↦ ∑ i, u i ω) = ∑ i, u i := by
    funext ω
    rw [Finset.sum_apply]
  have hm : AEMeasurable (fun ω ↦ ∑ i, u i ω) μ := by
    rw [he]
    exact Finset.aemeasurable_sum (Finset.univ : Finset (cellIndex d n k))
      (fun i _ ↦ hf i.val i.property)
  exact hm.div_const _

private theorem tilt_lintegral_latticeAverage_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n k : ℤ} (hnk : n ≤ k) (z : Vec d) {f : Ω → Vec d → ℝ} {B : ℝ≥0∞}
    (hn : ∀ ω x, 0 ≤ f ω x)
    (hf : ∀ i ∈ cellIndex d n k,
      let x := z + (3 : ℝ) ^ n • fun j ↦ (i j : ℝ)
      AEMeasurable (fun ω ↦ f ω x) μ ∧ (∫⁻ ω, ENNReal.ofReal (f ω x) ∂μ) ≤ B) :
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z n k (f ω)) ∂μ) ≤ B := by
  classical
  have hc := Prelim.ncard_cellIndex (d := d) hnk
  have hpos : 0 < (cellIndex d n k).ncard := by rw [hc]; positivity
  let I := cellIndex d n k
  let : Fintype I := (Set.finite_of_ncard_pos hpos).fintype
  let w : ℝ := (I.ncard : ℝ)⁻¹
  let x (i : I) := z + (3 : ℝ) ^ n • fun j ↦ (i.val j : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have he (ω : Ω) : ENNReal.ofReal (latticeAverage z n k (f ω)) =
      ENNReal.ofReal w * ∑ i : I, ENNReal.ofReal (f ω (x i)) := by
    simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hn ω (x i)), ← ENNReal.ofReal_mul hw]
    simp only [w, x, div_eq_mul_inv, mul_comm]
    rfl
  have hcard : Fintype.card I = I.ncard := (Nat.card_eq_fintype_card (α := I)).symm
  have hcount : ENNReal.ofReal w * (Fintype.card I : ℝ≥0∞) = 1 := by
    rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hw]
    have hpos' : 0 < (I.ncard : ℝ) := by exact_mod_cast hpos
    rw [show w * (I.ncard : ℝ) = 1 from inv_mul_cancel₀ hpos'.ne', ENNReal.ofReal_one]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum' _ (fun (i : I) _ ↦ (hf i.val i.property).1.ennreal_ofReal)]
  calc
    _ ≤ ENNReal.ofReal w * ∑ _ : I, B :=
      mul_le_mul_right (Finset.sum_le_sum fun (i : I) _ ↦ (hf i.val i.property).2) _
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hcount, one_mul]

private theorem tilt_linear_pointwise {p w a b : ℝ}
    (hp : 2 ≤ p) (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (p - 1) * b ≤ w * a ^ p + w ^ (1 - p) * b ^ p := by
  have hpow : 0 ≤ p - 1 := by linarith
  by_cases h : b ≤ w * a
  · have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha (p - 1))
    rw [show a ^ (p - 1) * (w * a) = w * a ^ p by
      rw [mul_left_comm, ← Real.rpow_add_one' ha (by linarith : p - 1 + 1 ≠ 0),
        sub_add_cancel]] at hm
    exact hm.trans (le_add_of_nonneg_right (by positivity))
  · have h' : a ≤ b / w := (le_div_iff₀ hw).2 (by linarith)
    have hm := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha h' hpow) hb
    have he : (b / w) ^ (p - 1) * b = w ^ (1 - p) * b ^ p := by
      rw [Real.div_rpow hb hw.le, div_mul_eq_mul_div, ← Real.rpow_add_one' hb (by linarith : p - 1 + 1 ≠ 0),
        sub_add_cancel, div_eq_mul_inv, ← Real.rpow_neg hw.le, neg_sub]
      exact mul_comm _ _
    exact (hm.trans_eq he).trans (le_add_of_nonneg_left (by positivity))

/-- Equation (8.28). The inflated top moment and the weighted defect moment control the linear
Taylor term by `Cpγ` times the fine-scale observation moment. -/
theorem linear_taylor_moment_of_inputs (C D : ℝ) (hC : 0 ≤ C) (hD : 0 < D) :
    ∃ C' : ℝ, 0 < C' ∧
    ∀ (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
      (γ p : ℝ), 0 < γ → 2 ≤ p →
    ∀ (m L c : ℤ), n + 2 ≤ c → c ≤ L →
    ∀ z : Vec d,
    let μ := M.P.toMeasure
    let a := fun ω z' y ↦ vecNorm (topObservationA M n e' obs m L c z z' y ω)
    let Y := fun ω z' y ↦ topRemainderY M n e' obs m L c z z' y ω
    let ρ := fun ω z' y ↦ defectObservation M n e' obs m L c z z' y ω
    let fine := observationMoment M n e' obs p c 0
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z (c - 2) (L - 2) fun z' ↦
      latticeAverage z' n (c - 2) fun y ↦
        (a ω z' y + Y ω z' y / (2 * p * Real.sqrt γ)) ^ p) ∂μ) ≤
      ENNReal.ofReal C * fine →
    (∀ i ∈ cellIndex d (c - 2) (L - 2),
      let z' := z + (3 : ℝ) ^ (c - 2) • fun j ↦ (i j : ℝ)
      (∀ k ∈ cellIndex d n (c - 2),
        AEMeasurable (fun ω ↦ ρ ω z' (z' + (3 : ℝ) ^ n • fun j ↦ (k j : ℝ))) μ) ∧
      (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2) fun y ↦
        vecNorm (ρ ω z' y) ^ p) ∂μ) ≤ ENNReal.ofReal ((D * p * γ) ^ p) * fine) →
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z (c - 2) (L - 2) fun z' ↦
      latticeAverage z' n (c - 2) fun y ↦ a ω z' y ^ (p - 1) * vecNorm (ρ ω z' y)) ∂μ) ≤
        ENNReal.ofReal (C' * p * γ) * fine := by
  refine ⟨D * (C + 1), by positivity, ?_⟩
  intro M n e' obs γ p hγ hp m L c hnc hcL z μ a Y ρ fine htop hdefect
  have hn : n ≤ c - 2 := by omega
  have hl : c - 2 ≤ L - 2 := by omega
  let w := D * p * γ
  have hw : 0 < w := by dsimp [w]; positivity
  let g := fun ω z' ↦ latticeAverage z' n (c - 2) fun y ↦ vecNorm (ρ ω z' y) ^ p
  let G := fun ω ↦ latticeAverage z (c - 2) (L - 2) (g ω)
  let F := fun ω ↦ latticeAverage z (c - 2) (L - 2) fun z' ↦
    latticeAverage z' n (c - 2) fun y ↦
      (a ω z' y + Y ω z' y / (2 * p * Real.sqrt γ)) ^ p
  have hg (i) (hi : i ∈ cellIndex d (c - 2) (L - 2)) :
      AEMeasurable (fun ω ↦ g ω (z + (3 : ℝ) ^ (c - 2) • fun j ↦ (i j : ℝ))) μ := by
    apply tilt_latticeAverage_aemeasurable hn
    intro k hk
    have hc : Continuous (vecNorm : Vec d → ℝ) := continuous_norm.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
    exact (hc.measurable.comp_aemeasurable ((hdefect i hi).1 k hk)).pow_const _
  have hG := tilt_latticeAverage_aemeasurable hl z hg
  have hg0 (ω) (z') : 0 ≤ g ω z' :=
    tilt_latticeAverage_nonneg hn z' fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _
  have hGbound : (∫⁻ ω, ENNReal.ofReal (G ω) ∂μ) ≤ ENNReal.ofReal (w ^ p) * fine :=
    tilt_lintegral_latticeAverage_le hl z hg0 fun i hi ↦ ⟨hg i hi, (hdefect i hi).2⟩
  have hp0 : 0 ≤ p := by linarith
  have hF0 (ω) : 0 ≤ F ω :=
    tilt_latticeAverage_nonneg hl z fun z' ↦ tilt_latticeAverage_nonneg hn z' fun y ↦
      Real.rpow_nonneg (add_nonneg (vecNorm_nonneg _) (div_nonneg
        (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) (by positivity))) _
  have hG0 (ω) : 0 ≤ G ω := tilt_latticeAverage_nonneg hl z (hg0 ω)
  have hle (ω) : latticeAverage z (c - 2) (L - 2) (fun z' ↦
      latticeAverage z' n (c - 2) fun y ↦ a ω z' y ^ (p - 1) * vecNorm (ρ ω z' y)) ≤
      w * F ω + w ^ (1 - p) * G ω := by
    dsimp only [F, G, g]
    rw [← tilt_latticeAverage_const_mul, ← tilt_latticeAverage_const_mul, ← tilt_latticeAverage_add hl]
    apply tilt_latticeAverage_mono hl
    intro z'
    rw [← tilt_latticeAverage_const_mul, ← tilt_latticeAverage_const_mul, ← tilt_latticeAverage_add hn]
    apply tilt_latticeAverage_mono hn
    intro y
    have ha : 0 ≤ a ω z' y := vecNorm_nonneg _
    have hY : 0 ≤ Y ω z' y := add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)
    exact (tilt_linear_pointwise hp hw ha (vecNorm_nonneg _)).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ha (le_add_of_nonneg_right (div_nonneg hY (by positivity))) hp0) hw.le) le_rfl)
  have hsum (ω) : ENNReal.ofReal (w * F ω + w ^ (1 - p) * G ω) =
      ENNReal.ofReal w * ENNReal.ofReal (F ω) + ENNReal.ofReal (w ^ (1 - p)) * ENNReal.ofReal (G ω) := by
    rw [ENNReal.ofReal_add (mul_nonneg hw.le (hF0 ω))
      (mul_nonneg (Real.rpow_nonneg hw.le _) (hG0 ω)), ENNReal.ofReal_mul hw.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hw.le _)]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (w * F ω + w ^ (1 - p) * G ω) ∂μ :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hle ω)
    _ = ENNReal.ofReal w * (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) +
        ENNReal.ofReal (w ^ (1 - p)) * (∫⁻ ω, ENNReal.ofReal (G ω) ∂μ) := by
      simp only [hsum]
      rw [lintegral_add_right' _ (hG.ennreal_ofReal.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal w * (ENNReal.ofReal C * fine) +
        ENNReal.ofReal (w ^ (1 - p)) * (ENNReal.ofReal (w ^ p) * fine) :=
      add_le_add (by gcongr) (by gcongr)
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hw.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hw.le _), ← Real.rpow_add hw,
        sub_add_cancel, Real.rpow_one, ← add_mul, ← ENNReal.ofReal_add (by positivity) hw.le]
      congr 2
      dsimp only [w]
      ring

end

end AZCondensed.Slopes
