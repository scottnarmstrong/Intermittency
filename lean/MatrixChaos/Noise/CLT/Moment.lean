module

public import MatrixChaos.Noise.CLT.Decomp
public import MatrixChaos.Noise.CLT.Cubes
public import MatrixChaos.Frozen.Defs.noiseRho
public import MatrixChaos.Frozen.Defs.tensorB
public import MatrixChaos.Frozen.Defs.energyExponent
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Noise.Moments3.Cube

/-! # The total `p`-th moment of the cube contributions

`sections/10-pf-noise.tex:44–52` (Steps 3 and 4): with cubes of side `L e^{-n}`, there are at most
`(2R+3)^d L^{-d} e^{nd}` of them, each with `p`-th moment at most
`C_L F^p ρ_t^p exp((γ b p (p-2) - p d) n / 2)`; the total is `M e^{-κ n}` with `κ > 0`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem isBounded_innerCube (r L : ℝ) (n : Fin d → ℤ) : Bornology.IsBounded (innerCube r L n) :=
  (PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin d => ℝ)).isBounded_preimage
    (Bornology.IsBounded.pi fun _ => Metric.isBounded_Icc _ _)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem innerCube_subset_preimage (n : ℕ) (L : ℝ) (a : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d))
    (hx : x ∈ innerCube (Real.exp (-n)) L a) :
    Real.exp n • (x - WithLp.toLp 2 fun i => L * Real.exp (-n) * a i) ∈ innerCube (1 : ℝ) L 0 := by
  simp only [innerCube, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
  intro i
  have h := hx i (Set.mem_univ _)
  have hef : Real.exp n * Real.exp (-n) = 1 := by rw [← Real.exp_add]; simp
  have he := (Real.exp_pos (n : ℝ)).le
  have e1 : Real.exp n * (L * Real.exp (-n) * a i) = L * a i := by
    calc _ = L * a i * (Real.exp n * Real.exp (-n)) := by ring
      _ = _ := by rw [hef, mul_one]
  rw [Set.mem_Icc] at h
  have e2 := mul_le_mul_of_nonneg_left h.1 he
  have e3 := mul_le_mul_of_nonneg_left h.2 he
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Int.cast_zero, mul_zero, zero_add,
    mul_one, Set.mem_Icc, Pi.zero_apply]
  constructor <;> nlinarith [hef, e1]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem card_cubeIndexBox_le {R L : ℝ} (hR : 0 ≤ R) (hL : 2 ≤ L) {n : ℕ} (hn : Real.log L ≤ n) :
    ((cubeIndexBox d R (L * Real.exp (-n))).card : ℝ) ≤
      (2 * R + 3) ^ d / L ^ d * Real.exp (n * d) := by
  have hL0 : 0 < L := by linarith
  have hρ : 0 < L * Real.exp (-n) := by positivity
  have hρ1 : L * Real.exp (-n) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (Real.log_le_iff_le_exp hL0).1 hn
  have h := card_cubeIndexBox_mul_le (d := d) hρ hR
  have h2 : (2 * R + 3 * (L * Real.exp (-n))) ^ d ≤ (2 * R + 3) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  have e : (L * Real.exp (-n)) ^ d = L ^ d * Real.exp (-(n * d)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  rw [e] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h3 : ((cubeIndexBox d R (L * Real.exp (-n))).card : ℝ) * (L ^ d * Real.exp (-(n * d))) *
      Real.exp (n * d) ≤ (2 * R + 3) ^ d * Real.exp (n * d) := by
    gcongr; exact h.trans h2
  have hx : Real.exp (-(n * d)) * Real.exp (n * d) = 1 := by rw [← Real.exp_add]; simp
  calc _ = ((cubeIndexBox d R (L * Real.exp (-n))).card : ℝ) * L ^ d *
        (Real.exp (-(n * d)) * Real.exp (n * d)) := by rw [hx, mul_one]
    _ = ((cubeIndexBox d R (L * Real.exp (-n))).card : ℝ) * (L ^ d * Real.exp (-(n * d))) *
        Real.exp (n * d) := by ring
    _ ≤ _ := h3

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem inv_rpow_mul_rpow_le (ρ p : ℝ) (hρ : 0 ≤ ρ) (hp : 0 ≤ p) : ρ⁻¹ ^ p * ρ ^ p ≤ 1 := by
  rw [← Real.mul_rpow (inv_nonneg.2 hρ) hρ]
  refine Real.rpow_le_one (by positivity) ?_ hp
  rcases hρ.eq_or_lt with h | h
  · simp [← h]
  · rw [inv_mul_cancel₀ h.ne']

/-- The total `p`-th moment of the rescaled cube contributions is at most `M e^{-κ n}`. -/
theorem block_moment_bound (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hdγ : (d : ℝ) ≤ β ^ 2)
    (hE' : IsJointVersion hX β E') {p : ℝ} (hp2 : 2 < p) (hp3 : p ≤ 3)
    (hsub : energyExponent d (1 / 2) β * (p / 2) < 2 * d) {R F : ℝ} (hΦ : IsAdm R F Φ)
    (hR : 0 ≤ R) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ L : ℝ, 2 ≤ L → ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, Real.log L ≤ n →
      ∀ t : ℝ≥0, (n : ℝ≥0) ≤ t →
      (∀ a ∈ cubeIndexBox d R (L * Real.exp (-n)), Integrable (fun ω =>
        |(noiseRho d (β ^ 2) t)⁻¹ * blockPairing E' Φ (innerCube (Real.exp (-n)) L a) n t ω| ^ p) P) ∧
      ∑ a ∈ cubeIndexBox d R (L * Real.exp (-n)), ∫ ω,
        |(noiseRho d (β ^ 2) t)⁻¹ * blockPairing E' Φ (innerCube (Real.exp (-n)) L a) n t ω| ^ p ∂P
        ≤ M * Real.exp (-κ * n) := by
  set b := tensorB d (1 / 2) with hb
  have hsub' : β ^ 2 * b * p < d := by unfold energyExponent at hsub; linarith
  refine ⟨(p - 2) * (d - β ^ 2 * b * p) / 2, by nlinarith, fun L hL => ?_⟩
  obtain ⟨C, hC, hcube⟩ := integral_abs_funPairing_cube_rpow_le hd hX hk rfl hdγ hE' hp2 hp3 hsub
    (A := innerCube (1 : ℝ) L 0) (measurableSet_innerCube _ _ _) (isBounded_innerCube _ _ _)
  have hF0 : 0 ≤ F := (frobNorm_nonneg _).trans (hΦ.2.1 0)
  have hρ (t : ℝ≥0) : 0 ≤ noiseRho d (β ^ 2) t := by
    unfold noiseRho; split
    · exact Real.sqrt_nonneg _
    · exact Real.exp_nonneg _
  refine ⟨(2 * R + 3) ^ d / L ^ d * (C * F ^ p), by positivity, fun n hn t hnt => ?_⟩
  obtain ⟨u, rfl⟩ := le_iff_exists_add.1 hnt
  have hblk (a) (ha : a ∈ cubeIndexBox d R (L * Real.exp (-n))) :
      Integrable (fun ω => |(noiseRho d (β ^ 2) (n + u))⁻¹ *
        blockPairing E' Φ (innerCube (Real.exp (-n)) L a) n (n + u) ω| ^ p) P ∧
      ∫ ω, |(noiseRho d (β ^ 2) (n + u))⁻¹ *
        blockPairing E' Φ (innerCube (Real.exp (-n)) L a) n (n + u) ω| ^ p ∂P ≤
        C * F ^ p * Real.exp ((β ^ 2 * b * p * (p - 2) - p * d) * n / 2) := by
    have hΨ := hΦ.indicator (measurableSet_innerCube (Real.exp (-n)) L a)
    obtain ⟨h1, h2⟩ := hcube n u (WithLp.toLp 2 fun i => L * Real.exp (-n) * a i) hΨ.1 hΨ.2.1
      (fun x hx => Set.indicator_of_notMem (fun h => hx (innerCube_subset_preimage n L a x h)) _)
    have e (ω) : |(noiseRho d (β ^ 2) (n + u))⁻¹ *
        blockPairing E' Φ (innerCube (Real.exp (-n)) L a) n (n + u) ω| ^ p =
        (noiseRho d (β ^ 2) (n + u))⁻¹ ^ p * |blockPairing E' Φ (innerCube (Real.exp (-n)) L a) n
          (n + u) ω| ^ p := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        abs_of_nonneg (inv_nonneg.2 (hρ _))]
    simp only [e]
    refine ⟨h1.const_mul _, ?_⟩
    rw [integral_const_mul]
    have h3 := inv_rpow_mul_rpow_le _ p (hρ (n + u)) (by linarith)
    have : 0 ≤ C * F ^ p * Real.exp ((β ^ 2 * b * p * (p - 2) - p * d) * n / 2) := by positivity
    calc _ ≤ (noiseRho d (β ^ 2) (n + u))⁻¹ ^ p * (C * F ^ p * noiseRho d (β ^ 2) (n + u) ^ p *
          Real.exp ((β ^ 2 * b * p * (p - 2) - p * d) * n / 2)) := by
          exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (inv_nonneg.2 (hρ _)) _)
      _ = ((noiseRho d (β ^ 2) (n + u))⁻¹ ^ p * noiseRho d (β ^ 2) (n + u) ^ p) *
          (C * F ^ p * Real.exp ((β ^ 2 * b * p * (p - 2) - p * d) * n / 2)) := by ring
      _ ≤ 1 * _ := by gcongr
      _ = _ := one_mul _
  refine ⟨fun a ha => (hblk a ha).1, ?_⟩
  refine (Finset.sum_le_sum fun a ha => (hblk a ha).2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc := card_cubeIndexBox_le (d := d) hR hL hn
  have : 0 ≤ C * F ^ p * Real.exp ((β ^ 2 * b * p * (p - 2) - p * d) * n / 2) := by positivity
  calc _ ≤ (2 * R + 3) ^ d / L ^ d * Real.exp (n * d) *
        (C * F ^ p * Real.exp ((β ^ 2 * b * p * (p - 2) - p * d) * n / 2)) := by gcongr
    _ = _ := by
        have : Real.exp (n * d) * Real.exp ((β ^ 2 * b * p * (p - 2) - p * d) * n / 2) =
            Real.exp (-((p - 2) * (d - β ^ 2 * b * p) / 2) * n) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = (2 * R + 3) ^ d / L ^ d * (C * F ^ p) * (Real.exp (n * d) *
              Real.exp ((β ^ 2 * b * p * (p - 2) - p * d) * n / 2)) := by ring
          _ = _ := by rw [this]

end MatrixChaos.Noise
