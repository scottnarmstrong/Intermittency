module

public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Frozen.Defs.blockLength
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Algsuperdiff.Section4.Support.AffineExcess
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.Common.Range.Arithmetic

/-!
# Bookkeeping for the pointwise bound of the remainder

AZ proof of Theorem `t.two.level`(b), Step 4 (`sections/09-two-levels.tex:558-564`): the weight
`3^{s(j-k)_+} ≤ (3/γ)^{1/128}`, the readout of the window estimates on one cube, and the
regrouping of the three per-cube defect bounds into `E_Q + √γ (∑_k X_k) P_Q`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `3^{s (j - k)_+} ≤ (3/γ)^{1/128}` when `j - k ≤ N h` and `s N ≤ 1/128` (`09:563`). -/
theorem twoRem_weight_le {κ γ s : ℝ} {h Nstar : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hκ : κ ∈ Set.Ioo (2 / 3 : ℝ) 1) (hh : (h : ℤ) = blockLength κ γ) (hs : 0 ≤ s)
    (hsN : s * Nstar ≤ 1 / 128) {j k : ℤ} (hjk : j - k ≤ (Nstar : ℤ) * h) :
    (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ (3 / γ) ^ (1 / 128 : ℝ) := by
  have h3 : (3 : ℝ) ^ (h : ℝ) ≤ 3 / γ := by
    have hb := (Range.block_length_bounds (κ := κ) (γ := γ) (h := h) hh).2
    have hlog : |Real.logb 3 γ| = -Real.logb 3 γ :=
      abs_of_nonpos (Real.logb_nonpos (by norm_num) hγ.le hγ1)
    have hle : (h : ℝ) ≤ -Real.logb 3 γ + 1 := by
      refine hb.trans (add_le_add ?_ le_rfl)
      rw [← hlog]
      exact mul_le_of_le_one_left (abs_nonneg _) hκ.2.le
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle).trans_eq ?_
    rw [Real.rpow_add three_pos, Real.rpow_neg zero_le_three,
      Real.rpow_logb three_pos (by norm_num) hγ, Real.rpow_one, inv_mul_eq_div]
  have hmax : max ((j : ℝ) - k) 0 ≤ (Nstar : ℝ) * h :=
    max_le (by exact_mod_cast hjk) (by positivity)
  have hexp : s * max ((j : ℝ) - k) 0 ≤ (h : ℝ) * (1 / 128) := by
    refine (mul_le_mul_of_nonneg_left hmax hs).trans ?_
    rw [← mul_assoc, mul_comm (h : ℝ)]
    exact mul_le_mul_of_nonneg_right hsN (Nat.cast_nonneg _)
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans ?_
  rw [Real.rpow_mul zero_le_three]
  exact Real.rpow_le_rpow (Real.rpow_nonneg zero_le_three _) h3 (by norm_num)

theorem twoRem_cubeOscillation_congr {U : Set (Vec d)} {l : ℤ} {f g : Vec d → ℝ}
    (h : f =ᵐ[volume.restrict U] g) : cubeOscillation U l f = cubeOscillation U l g := by
  have ha : volumeAverage U f = volumeAverage U g := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  unfold cubeOscillation normalizedL2On
  rw [ha]
  unfold volumeAverage
  congr 3
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

theorem twoRem_foEnergy_eq (σ ν : ℝ) (hσ : 0 ≤ σ) (U : Set (Vec d)) (G : Vec d → Vec d) :
    foEnergy σ ν U G = σ ^ (-(1 / 2 : ℝ)) * Real.sqrt ν *
      normalizedL2On U fun y ↦ vecNorm (G y) := by
  rw [foEnergy, Real.rpow_neg hσ, ← Real.sqrt_eq_rpow, mul_assoc]

theorem twoRem_foEnergy_congr (σ ν : ℝ) {U : Set (Vec d)} {G G' : Vec d → Vec d}
    (h : G =ᵐ[volume.restrict U] G') : foEnergy σ ν U G = foEnergy σ ν U G' := by
  unfold foEnergy normalizedL2On volumeAverage
  congr 4
  refine integral_congr_ae ?_
  filter_upwards [h] with p hp
  rw [hp]

/-- Readout of the window estimates `(c), (d)` of Lemma `l.two.window` on one cube of the
domain. -/
theorem twoRem_window_cube [NeZero d] {σ ν : ℝ} (hσ : 0 < σ) {c mΞ : ℤ} {zΞ : Vec d}
    {Y0 : ℝ≥0∞} {f : H1Function (cube zΞ mΞ)}
    (hen : ∀ w : Fin d → ℤ, latticePt (c - 2) w ∈ cube zΞ mΞ → ∀ l, c < l → l ≤ mΞ + 1 →
      ENNReal.ofReal (σ ^ (-(1 / 2 : ℝ)) * Real.sqrt ν *
        normalizedL2On (cube (latticePt (c - 2) w) l ∩ cube zΞ mΞ)
          fun p ↦ vecNorm (f.grad p)) ≤ Y0)
    (hfr : ∀ w : Fin d → ℤ, latticePt (c - 2) w ∈ cube zΞ mΞ →
      ∀ k j : ℤ, c < k → k ≤ j → j ≤ mΞ + 1 →
      ∑' l : {l : ℤ // l ≤ k}, ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((k - l : ℤ) : ℝ)) *
        averagedOscillation zΞ mΞ l f.toFun (cube (latticePt (c - 2) w) j ∩ cube zΞ mΞ) ^ 2) ≤
        Y0 ^ 2)
    {z : Vec d} {j : ℤ} (hz : ∃ w : Fin d → ℤ, z = latticePt (c - 2) w)
    (hsub : cube z j ⊆ cube zΞ mΞ) (hcj : c < j) (hjm : j ≤ mΞ) :
    ENNReal.ofReal (foEnergy σ ν (cube z j) f.grad) ≤ Y0 ∧
      ∀ k, c < k → k ≤ j → ∑' l : {l : ℤ // l ≤ k}, ENNReal.ofReal
        ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((k - l : ℤ) : ℝ)) *
          averagedOscillation zΞ mΞ l f.toFun (cube z j) ^ 2) ≤ Y0 ^ 2 := by
  obtain ⟨w, hw⟩ := hz
  have hmem : latticePt (c - 2) w ∈ cube zΞ mΞ := hw ▸ hsub (twoRem_centre_mem_cube z j)
  have hint : cube (latticePt (c - 2) w) j ∩ cube zΞ mΞ = cube z j := by
    rw [← hw]
    exact Set.inter_eq_left.2 hsub
  constructor
  · have h := hen w hmem j hcj (by omega)
    rw [hint] at h
    rwa [twoRem_foEnergy_eq _ _ hσ.le]
  · intro k hk hkj
    have h := hfr w hmem k j hk hkj (by omega)
    rwa [hint] at h

private theorem twoRem_alg_shell {c₁ c₂ K γ : ℝ} {X br B : ℝ≥0∞} (hc₁ : 0 ≤ c₁)
    (hbr : br ≤ ENNReal.ofReal c₂ * B) (hK : c₁ * c₂ ≤ K) :
    ENNReal.ofReal (c₁ * Real.sqrt γ) * X * br ≤
      ENNReal.ofReal (Real.sqrt γ) * X * (ENNReal.ofReal K * B) := by
  refine (mul_le_mul' le_rfl hbr).trans ?_
  rw [ENNReal.ofReal_mul hc₁]
  calc _ = (ENNReal.ofReal c₁ * ENNReal.ofReal c₂) *
        (ENNReal.ofReal (Real.sqrt γ) * X * B) := by ring
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (Real.sqrt γ) * X * B) := by
      rw [← ENNReal.ofReal_mul hc₁]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hK) le_rfl
    _ = _ := by ring

private theorem twoRem_alg_one_le {r : ℝ} (hr : 1 ≤ r) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hr

/-- Regrouping of the defect of a cube of the parent chain. -/
theorem twoRem_alg_parent {Cp Cd Cψ M₁ K γ δ A : ℝ} (hCp : 0 ≤ Cp) (hCd : 0 ≤ Cd) (hCψ : 0 ≤ Cψ)
    (hM : 1 ≤ M₁) (hM' : Cp * (1 + Cd + Cψ) ≤ M₁) (hK1 : 1 ≤ K) (hK : Cp * Cd * M₁ ≤ K)
    {D X e16 es Y₁ Y₂ Yn₁ Yn₂ Ψ T : ℝ≥0∞} (hT : 1 ≤ T)
    (hD : D ≤ e16 * Y₁ + ENNReal.ofReal (Cp * (Cd * Real.sqrt γ)) * X *
      (ENNReal.ofReal A * es * (1 + es) * Y₁ +
        ENNReal.ofReal Cp * (Yn₁ + ENNReal.ofReal (Cd * δ) + ENNReal.ofReal Cψ * Ψ))) :
    D ≤ ENNReal.ofReal K * (T * (e16 * (Y₁ + Y₂))) + ENNReal.ofReal (Real.sqrt γ) * X *
      (ENNReal.ofReal K * (T * (ENNReal.ofReal A * ((es * (1 + es)) * (Y₁ + Y₂)) +
        (Yn₁ + Yn₂ + Ψ + ENNReal.ofReal δ)))) := by
  set W := Yn₁ + Yn₂ + Ψ + ENNReal.ofReal δ with hW
  have hYn : Yn₁ ≤ W := le_trans (le_trans le_self_add le_self_add) le_self_add
  have hΨ : Ψ ≤ W := le_trans le_add_self le_self_add
  have hδW : ENNReal.ofReal (Cd * δ) ≤ ENNReal.ofReal Cd * W := by
    rw [ENNReal.ofReal_mul hCd]
    exact mul_le_mul' le_rfl le_add_self
  have hsum : Yn₁ + ENNReal.ofReal (Cd * δ) + ENNReal.ofReal Cψ * Ψ ≤
      ENNReal.ofReal (1 + Cd + Cψ) * W := by
    rw [ENNReal.ofReal_add (by linarith only [hCd]) hCψ, ENNReal.ofReal_add zero_le_one hCd,
      ENNReal.ofReal_one, add_mul, add_mul, one_mul]
    exact add_le_add (add_le_add hYn hδW) (mul_le_mul' le_rfl hΨ)
  refine hD.trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (le_mul_of_one_le_left' (twoRem_alg_one_le hK1))
    exact (mul_le_mul' le_rfl le_self_add).trans (le_mul_of_one_le_left' hT)
  · rw [← mul_assoc Cp]
    refine twoRem_alg_shell (c₂ := M₁) (mul_nonneg hCp hCd) ?_ hK
    refine le_trans ?_ (mul_le_mul' le_rfl (le_mul_of_one_le_left' hT))
    rw [mul_add (ENNReal.ofReal M₁)]
    refine add_le_add (le_trans ?_ (le_mul_of_one_le_left' (twoRem_alg_one_le hM))) ?_
    · simp only [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_self_add))
    · refine (mul_le_mul' le_rfl hsum).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hCp]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hM') le_rfl

/-- Regrouping of the defect of a cube of the child chain. -/
theorem twoRem_alg_child {Cc Cd K γ t A : ℝ} (hCc : 0 ≤ Cc) (hCd : 0 ≤ Cd)
    (hK1 : 1 ≤ K) (hK : Cc * Cd ≤ K) {D X X' e16 es Y₁ Y₂ Yn₁ Yn₂ Ψ δ T : ℝ≥0∞}
    (ht : ENNReal.ofReal t ≤ T) (hX : X' ≤ X)
    (hD : D ≤ ENNReal.ofReal t * (e16 * Y₂ + ENNReal.ofReal (Cc * (Cd * Real.sqrt γ)) * X' *
      (ENNReal.ofReal A * es * (1 + es) * Y₂ + Yn₂))) :
    D ≤ ENNReal.ofReal K * (T * (e16 * (Y₁ + Y₂))) + ENNReal.ofReal (Real.sqrt γ) * X *
      (ENNReal.ofReal K * (T * (ENNReal.ofReal A * ((es * (1 + es)) * (Y₁ + Y₂)) +
        (Yn₁ + Yn₂ + Ψ + δ)))) := by
  set B := ENNReal.ofReal A * ((es * (1 + es)) * (Y₁ + Y₂)) + (Yn₁ + Yn₂ + Ψ + δ) with hB
  have hbr : ENNReal.ofReal A * es * (1 + es) * Y₂ + Yn₂ ≤ ENNReal.ofReal 1 * B := by
    rw [ENNReal.ofReal_one, one_mul]
    refine add_le_add ?_ (le_trans (le_trans le_add_self le_self_add) le_self_add)
    simp only [mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl le_add_self))
  refine (hD.trans (mul_le_mul' ht (add_le_add le_rfl ?_))).trans
    (b := T * (e16 * Y₂ + ENNReal.ofReal (Real.sqrt γ) * X * (ENNReal.ofReal K * B))) ?_
  · rw [← mul_assoc Cc]
    refine (mul_le_mul' (mul_le_mul' le_rfl hX) le_rfl).trans ?_
    exact twoRem_alg_shell (c₂ := 1) (mul_nonneg hCc hCd) hbr (by rwa [mul_one])
  · rw [mul_add]
    refine add_le_add ?_ (le_of_eq (by ring))
    refine le_trans ?_ (le_mul_of_one_le_left' (twoRem_alg_one_le hK1))
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl le_add_self)

/-- Regrouping of the defect of a descending cube. -/
theorem twoRem_alg_descent {Cx Cd Cψ M₁ K γ δ t A : ℝ} (hCx : 0 ≤ Cx) (hCd : 0 ≤ Cd)
    (hCψ : 0 ≤ Cψ) (hM : 1 ≤ M₁) (hM' : 1 + Cψ + Cd ≤ M₁) (hK1 : 1 ≤ K)
    (hK : Cx * Cd * M₁ ≤ K) {D X e16 es Y₁ Y₂ Yn₁ Yn₂ Ψ Z DD T : ℝ≥0∞} (hT : 1 ≤ T)
    (ht : ENNReal.ofReal t ≤ T)
    (hD : D ≤ e16 * Z + ENNReal.ofReal (Cx * Cd) * (es * (1 + es) * DD) +
      ENNReal.ofReal (Cx * Cd * Real.sqrt γ) * X *
        (ENNReal.ofReal A * es * (1 + es) * (Y₁ + ENNReal.ofReal t * Y₂) +
          (Yn₁ + ENNReal.ofReal t * Yn₂ + ENNReal.ofReal Cψ * Ψ + ENNReal.ofReal (Cd * δ)))) :
    D ≤ ENNReal.ofReal K * (e16 * Z + es * (1 + es) * DD) +
      ENNReal.ofReal (Real.sqrt γ) * X *
        (ENNReal.ofReal K * (T * (ENNReal.ofReal A * ((es * (1 + es)) * (Y₁ + Y₂)) +
          (Yn₁ + Yn₂ + Ψ + ENNReal.ofReal δ)))) := by
  set W := Yn₁ + Yn₂ + Ψ + ENNReal.ofReal δ with hW
  have hTK : ∀ q : ℝ≥0∞, q ≤ T * q := fun q ↦ le_mul_of_one_le_left' hT
  have hCxK : Cx * Cd ≤ K := (le_mul_of_one_le_right (mul_nonneg hCx hCd) hM).trans hK
  have hfirst : ENNReal.ofReal A * es * (1 + es) * (Y₁ + ENNReal.ofReal t * Y₂) ≤
      T * (ENNReal.ofReal A * ((es * (1 + es)) * (Y₁ + Y₂))) := by
    have hY : Y₁ + ENNReal.ofReal t * Y₂ ≤ T * (Y₁ + Y₂) := by
      rw [mul_add]
      exact add_le_add (hTK _) (mul_le_mul' ht le_rfl)
    exact (mul_le_mul' le_rfl hY).trans (le_of_eq (by ring))
  have hsecond : Yn₁ + ENNReal.ofReal t * Yn₂ + ENNReal.ofReal Cψ * Ψ +
      ENNReal.ofReal (Cd * δ) ≤ T * (ENNReal.ofReal M₁ * W) := by
    have h12 : Yn₁ + ENNReal.ofReal t * Yn₂ ≤ T * W := by
      refine (add_le_add (hTK Yn₁) (mul_le_mul' ht le_rfl)).trans ?_
      rw [← mul_add]
      exact mul_le_mul' le_rfl (le_trans le_self_add le_self_add)
    have h34 : ENNReal.ofReal Cψ * Ψ + ENNReal.ofReal (Cd * δ) ≤
        ENNReal.ofReal (Cψ + Cd) * W := by
      rw [ENNReal.ofReal_add hCψ hCd, add_mul, ENNReal.ofReal_mul hCd]
      exact add_le_add (mul_le_mul' le_rfl (le_trans le_add_self le_self_add))
        (mul_le_mul' le_rfl le_add_self)
    rw [add_assoc]
    refine (add_le_add h12 (h34.trans (hTK _))).trans ?_
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    have hsum : 1 + (Cψ + Cd) ≤ M₁ := by linarith only [hM']
    refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.ofReal_le_ofReal hsum) le_rfl)
    rw [ENNReal.ofReal_add zero_le_one (add_nonneg hCψ hCd), ENNReal.ofReal_one, add_mul,
      one_mul]
  refine hD.trans (add_le_add ?_ ?_)
  · rw [mul_add (ENNReal.ofReal K)]
    exact add_le_add (le_mul_of_one_le_left' (twoRem_alg_one_le hK1))
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hCxK) le_rfl)
  · refine twoRem_alg_shell (c₂ := M₁) (mul_nonneg hCx hCd) ?_ hK
    refine (add_le_add (hfirst.trans (le_mul_of_one_le_left' (twoRem_alg_one_le hM)))
      hsecond).trans (le_of_eq ?_)
    ring

end AnomalousScaling.TwoLevel
