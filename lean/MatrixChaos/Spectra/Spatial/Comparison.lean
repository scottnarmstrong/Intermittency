module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.euclidNorm
import MatrixChaos.Spectra.Coordinates
import MatrixChaos.Spectra.Spatial.Expansion
import MatrixChaos.Spectra.Spatial.Band
import MatrixChaos.Spectra.QR.Algebra
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.SatisfiesK2_apply_zero

/-! # Lemma 12.7: spatial comparison

Source: *Matrix multiplicative chaos*, `sections/12-spectra.tex:116-125`. The proof applies the
deterministic bounds of `Spatial/Expansion.lean` on the event where the flow starts at the identity
at all points, and absorbs the constants for large `t`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

universe uLaw

variable {d : ℕ}

/-- `t e^{-b t}` is small for `t ≥ 2 A / b²`. -/
private theorem mul_exp_neg_le_one {A b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (h : 2 * A / b ^ 2 ≤ t) : A * t * Real.exp (-(b * t)) ≤ 1 := by
  have h₁ := Real.quadratic_le_exp_of_nonneg (show 0 ≤ b * t by positivity)
  rw [div_le_iff₀ (by positivity)] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_right h ht.le
  nlinarith [mul_pos hb ht]

private theorem abs_sub_le_of_abs_exp_sub_le {a b r : ℝ} (hr : r ≤ 1 / 2)
    (h : |Real.exp a - Real.exp b| ≤ r * Real.exp b) : |a - b| ≤ 2 * r := by
  have hb := Real.exp_pos b
  have h₁ : |Real.exp (a - b) - 1| ≤ r := by
    rw [Real.exp_sub, div_sub_one hb.ne', abs_div, abs_of_pos hb]
    exact (div_le_iff₀ hb).mpr h
  obtain ⟨hl, hu⟩ := abs_le.mp h₁
  have hr0 : 0 ≤ r := (abs_nonneg _).trans h₁
  refine abs_le.mpr ⟨?_, by linarith [Real.add_one_le_exp (a - b)]⟩
  -- `e^{b - a} ≤ 1 / (1 - r) ≤ 1 + 2 r`
  have h₂ : Real.exp (b - a) * Real.exp (a - b) = 1 := by
    rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
  have h₃ := Real.add_one_le_exp (b - a)
  by_contra! hlt
  nlinarith [mul_le_mul (show 1 + 2 * r ≤ Real.exp (b - a) by linarith)
    (show 1 - r ≤ Real.exp (a - b) by linarith) (by linarith) (Real.exp_pos _).le]

/-- The two deterministic bounds with common constants for all `m ≤ d`. -/
private theorem exists_common_constants (hd : 2 ≤ d) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G G' B B' : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (hG : ∀ i, (G i).det ≠ 0) (hG' : ∀ i, (G' i).det ≠ 0) (z : Fin d → ℝ) (τ t : ℝ),
      0 < n → z ∈ sumZero d → 0 ≤ τ → G 0 = G' 0 → G 0 ∈ orthogonalGroup (Fin d) ℝ →
      (∀ i < n, G (i + 1) = B i * G i) → (∀ i < n, G' (i + 1) = B' i * G' i) →
      (∀ i ≤ n, ∀ k, |qrLog (G i) (hG i) k - i * z k| ≤ τ) →
      (∀ i < n, matrixOpNorm (B i) ≤ Real.exp τ) →
      (∀ i < n, matrixOpNorm (B' i - B i) ≤ D * Real.exp (i - t + τ)) →
      C * n * Real.exp (-τ) ≤ 1 → C * Real.exp (n - t + C * τ) ≤ 1 →
      matrixOpNorm (G' n) ≤ C * Real.exp (n * topSum 1 (by omega) z + C * τ) ∧
      ∀ (m : ℕ) (hm : m ≤ d), topSum m hm z - prefixSum m hm z ≤ 1 →
        |Real.exp (prefixSum m hm (qrLog (G' n) (hG' n))) -
          Real.exp (prefixSum m hm (qrLog (G n) (hG n)))| ≤
        C * n * Real.exp (n - t + C * τ) * Real.exp (prefixSum m hm (qrLog (G n) (hG n))) := by
  obtain ⟨C₀, K₀, hC₀, hK₀, h₀⟩ := spatial_product_norm_le hd D hD
  choose C K hC hK h using fun m : Fin (d + 1) =>
    spatial_product_prefixSum_sub_le hd (Nat.lt_succ_iff.mp m.isLt) D hD
  let A := C₀ + K₀ + ∑ m, (C m + K m)
  have hs (m : Fin (d + 1)) : C m + K m ≤ ∑ m, (C m + K m) :=
    Finset.single_le_sum (f := fun m => C m + K m) (fun m _ => (add_pos (hC m) (hK m)).le)
      (Finset.mem_univ m)
  have hs0 : 0 ≤ ∑ m, (C m + K m) := Finset.sum_nonneg fun m _ => (add_pos (hC m) (hK m)).le
  have h0C : C₀ ≤ A := by linarith [show A = C₀ + K₀ + ∑ m, (C m + K m) from rfl]
  have h0K : K₀ ≤ A := by linarith [show A = C₀ + K₀ + ∑ m, (C m + K m) from rfl]
  have hmC (m : Fin (d + 1)) : C m ≤ A := by
    linarith [hs m, hK m, show A = C₀ + K₀ + ∑ m, (C m + K m) from rfl]
  have hmK (m : Fin (d + 1)) : K m ≤ A := by
    linarith [hs m, hC m, show A = C₀ + K₀ + ∑ m, (C m + K m) from rfl]
  refine ⟨A, hC₀.trans_le h0C, ?_⟩
  intro n G G' B B' hG hG' z τ t hn hz hτ h0 h0o hstep hstep' hL hB hBB hs₁ hs₂
  have hA₁ {c : ℝ} (hc : c ≤ A) : c * n * Real.exp (-τ) ≤ 1 := by
    refine le_trans ?_ hs₁
    gcongr
  have hexp {k : ℝ} (hk : k ≤ A) (u : ℝ) : Real.exp (u + k * τ) ≤ Real.exp (u + A * τ) := by
    gcongr
  have hA₂ {c k : ℝ} (hc : c ≤ A) (hk : k ≤ A) : c * Real.exp (n - t + k * τ) ≤ 1 :=
    (mul_le_mul hc (hexp hk _) (Real.exp_pos _).le (hC₀.le.trans h0C)).trans hs₂
  refine ⟨(h₀ n G G' B B' hG z τ t hn hz hτ h0 h0o hstep hstep' hL hB hBB (hA₁ h0C)
    (hA₂ h0C h0K)).trans
      (mul_le_mul h0C (hexp h0K _) (Real.exp_pos _).le (hC₀.le.trans h0C)), ?_⟩
  intro m hm htop
  let m' : Fin (d + 1) := ⟨m, Nat.lt_succ_iff.mpr hm⟩
  refine (h m' n G G' B B' hG hG' z τ t hn hz hτ h0 hstep hstep' hL hB hBB htop (hA₁ (hmC m'))
    (hA₂ (hmC m') (hmK m'))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (hmC m') n.cast_nonneg)
    (hexp (hmK m') _) (Real.exp_pos _).le (mul_nonneg (hC₀.le.trans h0C) n.cast_nonneg))
    (Real.exp_pos _).le

/-- Lemma 12.7 (`12-spectra.tex:116-118`), spatial comparison. There is `C_d` such that for
`0 < η < 1/2` and `0 < ε ≤ η / C_d` there is `t₁(η, ε)` with: for a constant frame `Ξ₀`, almost
surely, for all `x ∈ ℝ^d`, `z ∈ 𝔞` and `t ≥ t₁`, with `j := ⌊(1 - η) t⌋`, if
`max_{i ≤ j} |L(i, x) - i z| ≤ ε t` and `max_{i < j} Υ_i(x) ≤ e^{ε t}`, then for all
`y ∈ B(x, 2√d e^{-t})`:
(i) `|Γ_j(y)| ≤ e^{j S*_1(z) + C_d ε t}`; (ii) `|S_m(L(j, y)) - S_m(L(j, x))| ≤ e^{-η t / 2}` for
every
`m` with `S*_m(z) - S_m(z) ≤ 1`. The sample-path statement is made almost surely, on the event
where `Γ_0 = Id` and the bands multiply. -/
theorem spatial_comparison (hd : 2 ≤ d) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ η ε : ℝ, 0 < η → η < 1 / 2 → 0 < ε → ε ≤ η / Cd →
    ∃ t₁ : ℝ, ∀ {Ω : Type uLaw} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (σS2 σΩ2 : ℝ)
      (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), 0 < σS2 → 0 ≤ σΩ2 → SatisfiesK2 k₀ 1 φ →
      ∀ (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ), β ≠ 0 → energyExponent d σS2 β < 2 * d →
      ∀ E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
        ∀ (hE' : IsSmoothContVersion hX β E'),
      ∀ Ξ₀ (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ),
      let L := fun (i : ℕ) ω x => qrLog (detOneFlow σS2 σΩ2 β E' i ω x * Ξ₀)
        (detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) i ω x)
      ∀ᵐ ω ∂P, ∀ (x : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℝ), z ∈ sumZero d →
        ∀ t : ℝ, t₁ ≤ t →
          (∀ i : ℕ, i ≤ ⌊(1 - η) * t⌋₊ →
            euclidNorm (L i ω x - (i : ℝ) • z) ≤ ε * t) →
          (∀ i : ℕ, i < ⌊(1 - η) * t⌋₊ →
            bandModulus hE' i ω x ≤ ENNReal.ofReal (Real.exp (ε * t))) →
          ∀ y ∈ Metric.ball x (2 * Real.sqrt d * Real.exp (-t)),
            matrixOpNorm (detOneFlow σS2 σΩ2 β E' ⌊(1 - η) * t⌋₊ ω y) ≤
                Real.exp (⌊(1 - η) * t⌋₊ * topSum 1 (by omega) z + Cd * ε * t) ∧
            ∀ (m : ℕ) (hm : m ≤ d), topSum m hm z - prefixSum m hm z ≤ 1 →
              |prefixSum m hm (L ⌊(1 - η) * t⌋₊ ω y) -
                  prefixSum m hm (L ⌊(1 - η) * t⌋₊ ω x)| ≤
                Real.exp (-(η * t / 2)) := by
  have hD : 0 ≤ 2 * Real.sqrt d := by positivity
  obtain ⟨C, hC, hdet⟩ := exists_common_constants hd (2 * Real.sqrt d) hD
  refine ⟨4 * C + 1, by positivity, ?_⟩
  intro η ε hη hη2 hε hεη
  refine ⟨2 + 4 * C / ε ^ 2 + 64 * C / η ^ 2, ?_⟩
  intro Ω _ P _ X σS2 σΩ2 k₀ φ hS hΩ hk₀ hX β hβ hv E' hE' Ξ₀ hΞ₀ L
  filter_upwards [ae_forall_detOneFlow_zero hd (hk₀.satisfiesK1 hd) (hk₀.apply_zero hd) hE']
    with ω hω
  intro x z hz t ht hLz hΥ y hy
  have h4 : 0 ≤ 4 * C / ε ^ 2 := by positivity
  have h64 : 0 ≤ 64 * C / η ^ 2 := by positivity
  have ht2 : 2 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hsmall₁ : 2 * C * t * Real.exp (-(ε * t)) ≤ 1 :=
    mul_exp_neg_le_one hε ht0 (by
      rw [show 2 * (2 * C) / ε ^ 2 = 4 * C / ε ^ 2 by ring]
      linarith)
  have hsmall₂ : 2 * C * t * Real.exp (-(η / 4 * t)) ≤ 1 :=
    mul_exp_neg_le_one (by positivity) ht0 (by
      rw [show 2 * (2 * C) / (η / 4) ^ 2 = 64 * C / η ^ 2 by field_simp; ring]
      linarith)
  set n := ⌊(1 - η) * t⌋₊ with hn
  have hnle : (n : ℝ) ≤ (1 - η) * t := Nat.floor_le (by nlinarith)
  have hnt : (n : ℝ) ≤ t := by nlinarith
  have hn0 : 0 < n := Nat.floor_pos.mpr (by nlinarith)
  have hCε : (4 * C + 1) * ε ≤ η := by
    rwa [le_div_iff₀ (by positivity), mul_comm] at hεη
  have hCεt : (4 * C + 1) * ε * t ≤ η * t := mul_le_mul_of_nonneg_right hCε ht0.le
  have hεt : 0 < ε * t := mul_pos hε ht0
  have hexp : Real.exp (n - t + C * (ε * t)) ≤
      Real.exp (-(η / 4 * t)) * Real.exp (-(η * t / 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hdist : dist y x < 2 * Real.sqrt d * Real.exp (-t) := hy
  let G (y : EuclideanSpace ℝ (Fin d)) (i : ℕ) := detOneFlow σS2 σΩ2 β E' i ω y * Ξ₀
  let B (y : EuclideanSpace ℝ (Fin d)) (i : ℕ) :=
    bandFlow σS2 σΩ2 β E' i (i + 1) ω y (le_add_of_nonneg_right zero_le_one)
      (detOneFlow_det_ne_zero hE' i ω y)
  have hG (y : EuclideanSpace ℝ (Fin d)) (i : ℕ) : (G y i).det ≠ 0 :=
    detOneFlow_mul_frame_det_ne_zero hE' (fun _ => hΞ₀) i ω y
  have hstep (y : EuclideanSpace ℝ (Fin d)) (i : ℕ) : G y (i + 1) = B y i * G y i := by
    simp only [G, B, bandFlow, Nat.cast_add, Nat.cast_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _⁻¹, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (detOneFlow_det_ne_zero hE' i ω y)), Matrix.one_mul]
  have hzero (y : EuclideanSpace ℝ (Fin d)) : G y 0 = Ξ₀ := by
    simp only [G, Nat.cast_zero, hω y, Matrix.one_mul]
  have hband (i : ℕ) (hi : i < n) := bandFlow_bounds_of_bandModulus_le hE' i ω x
    (Real.exp_pos (ε * t)).le (hΥ i hi) (y := y) (by
      refine Metric.mem_closedBall.mpr (hdist.le.trans ?_)
      have hin : (i : ℝ) ≤ t := (Nat.cast_le.mpr hi.le).trans hnt
      gcongr
      norm_num)
  obtain ⟨h₁, h₂⟩ := hdet n (G x) (G y) (B x) (B y) (hG x) (hG y) z (ε * t) t hn0 hz hεt.le
    ((hzero x).trans (hzero y).symm) ((hzero x).symm ▸ hΞ₀) (fun i _ => hstep x i)
    (fun i _ => hstep y i) (fun i hi k => (abs_apply_le_euclidNorm _ k).trans (hLz i hi))
    (fun i hi => (hband i hi).1)
    (fun i hi => (hband i hi).2.trans (by
      calc _ ≤ Real.exp i * Real.exp (ε * t) * (2 * Real.sqrt d * Real.exp (-t)) := by gcongr
        _ = 2 * Real.sqrt d * Real.exp (i - t + ε * t) := by
          rw [Real.exp_add, sub_eq_add_neg, Real.exp_add]
          ring))
    (by
      refine le_trans ?_ hsmall₁
      gcongr
      linarith)
    (by
      calc _ ≤ C * (Real.exp (-(η / 4 * t)) * 1) := by
            refine mul_le_mul_of_nonneg_left (hexp.trans ?_) hC.le
            gcongr
            exact Real.exp_le_one_iff.mpr (by linarith [mul_pos hη ht0])
        _ ≤ 2 * C * t * Real.exp (-(η / 4 * t)) := by
            rw [mul_one]
            gcongr
            nlinarith
        _ ≤ 1 := hsmall₂)
  constructor
  · have hG' : matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω y) = matrixOpNorm (G y n) := by
      rw [← qr_matrixOpNorm_orthogonal_mul_mul _ (one_mem _) hΞ₀, Matrix.one_mul]
    rw [hG']
    refine h₁.trans ?_
    have hCe : C ≤ Real.exp (ε * t) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hsmall₁
      nlinarith
    calc _ ≤ Real.exp (ε * t) * Real.exp (n * topSum 1 (by omega) z + C * (ε * t)) := by gcongr
      _ = Real.exp (ε * t + (n * topSum 1 (by omega) z + C * (ε * t))) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  · intro m hm htop
    have hr : C * n * Real.exp (n - t + C * (ε * t)) ≤ 1 / 2 * Real.exp (-(η * t / 2)) := by
      calc _ ≤ C * t * (Real.exp (-(η / 4 * t)) * Real.exp (-(η * t / 2))) := by gcongr
        _ = 1 / 2 * (2 * C * t * Real.exp (-(η / 4 * t))) * Real.exp (-(η * t / 2)) := by ring
        _ ≤ 1 / 2 * 1 * Real.exp (-(η * t / 2)) := by gcongr
        _ = _ := by ring
    have hle : Real.exp (-(η * t / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_pos hη ht0])
    have h₃ := abs_sub_le_of_abs_exp_sub_le (by linarith) (h₂ m hm htop)
    exact h₃.trans (by linarith)

end MatrixChaos
