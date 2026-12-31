module

public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.obsRemV
public import AnomalousScaling.Frozen.sub_mem_cellIndex
public import AnomalousScaling.Frozen.subcube_subset_cube

/-!
# The chain of cubes

AZ `sections/11-second-order.tex:108-139`. The scales `L_s` and the number `top`, the windows
`V_s(y)` (given by their centres, in units of `3^n`), the vectors `η`, the fresh matrices `T`, the
remainders `r`, the weights `Υ_s`, and (e.so.mono), (e.so.top).

The objects `η_{s,y}`, `T_s`, `r_{s,y}` are written for scales `k ≤ l`; those of the chain are
`soEta` at `L_s`, `soFresh` and `soRem` at `(k, l) = (L_{s-1}, L_s)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

/-! ### The scales -/

/-- `top = 1 + ⌊(L' - L₀)/w⌋`, `L₀ = n + 2`, with `w = J h` (`11:114`). -/
@[expose] def soTop (n L' w : ℤ) : ℕ := 1 + ((L' - (n + 2)) / w).toNat

/-- The scales `L_s`: `L₀ = n + 2`, `L_s = L' - (top - 1 - s) w` for `1 ≤ s < top` and
`L_top = L` (`11:112-114`). -/
@[expose] def soScale (n L' L w : ℤ) (s : ℕ) : ℤ :=
  if s = 0 then n + 2
  else if s < soTop n L' w then L' - ((soTop n L' w - 1 - s : ℕ) : ℤ) * w else L

theorem soScale_zero (n L' L w : ℤ) : soScale n L' L w 0 = n + 2 := rfl

theorem soScale_of_lt {n L' L w : ℤ} {s : ℕ} (hs : 1 ≤ s) (ht : s < soTop n L' w) :
    soScale n L' L w s = L' - ((soTop n L' w : ℤ) - 1 - s) * w := by
  rw [soScale, ite_eq_right (by omega), ite_eq_left ht,
    show ((soTop n L' w - 1 - s : ℕ) : ℤ) = (soTop n L' w : ℤ) - 1 - s by omega]

theorem soScale_top {n L' L w : ℤ} : soScale n L' L w (soTop n L' w) = L := by
  rw [soScale, ite_eq_right (by unfold soTop; omega), ite_eq_right (lt_irrefl _)]

theorem two_le_soTop {n L' w : ℤ} (hw : 0 < w) (h : w ≤ L' - (n + 2)) : 2 ≤ soTop n L' w := by
  have h1 : (1 : ℤ) ≤ (L' - (n + 2)) / w := (Int.le_ediv_iff_mul_le hw).2 (by omega)
  unfold soTop
  omega

theorem soScale_top_sub_one {n L' L w : ℤ} (hw : 0 < w) (h : w ≤ L' - (n + 2)) :
    soScale n L' L w (soTop n L' w - 1) = L' := by
  have ht := two_le_soTop hw h
  rw [soScale_of_lt (by omega) (by omega),
    show (soTop n L' w : ℤ) - 1 - ((soTop n L' w - 1 : ℕ) : ℤ) = 0 by omega, zero_mul, sub_zero]

/-- `L₁ - L₀ ∈ [w, 2w)` (`11:117`). -/
theorem soScale_one {n L' L w : ℤ} (hw : 0 < w) (h : w ≤ L' - (n + 2)) :
    n + 2 + w ≤ soScale n L' L w 1 ∧ soScale n L' L w 1 < n + 2 + 2 * w := by
  have ht := two_le_soTop hw h
  have hq : (soTop n L' w : ℤ) = 1 + (L' - (n + 2)) / w := by
    have := Int.ediv_nonneg (show 0 ≤ L' - (n + 2) by omega) hw.le
    unfold soTop
    omega
  have h1 := Int.mul_ediv_add_emod (L' - (n + 2)) w
  have h2 := Int.emod_nonneg (L' - (n + 2)) hw.ne'
  have h3 := Int.emod_lt_of_pos (L' - (n + 2)) hw
  have he : soScale n L' L w 1 = n + 2 + w + (L' - (n + 2)) % w := by
    rw [soScale_of_lt le_rfl (by omega), hq, Nat.cast_one]
    linear_combination -h1
  omega

/-- `L_s - L_{s-1} = w` for `1 < s < top` (`11:117`). -/
theorem soScale_sub {n L' L w : ℤ} {s : ℕ} (hs : 2 ≤ s) (ht : s < soTop n L' w) :
    soScale n L' L w s = soScale n L' L w (s - 1) + w := by
  rw [soScale_of_lt (by omega) ht, soScale_of_lt (by omega) (by omega),
    show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega]
  ring

/-- For `1 ≤ s < top`, `L_s` is a scale `m_a` of the residue `r` with `a ≤ b - 1`
(`11:119`). -/
theorem soScale_eq_residueScale {n : ℤ} {h r b j J : ℕ} (hr : r < h) (hJ : 1 ≤ J)
    (hb : J + j + 1 ≤ b) {L' L : ℤ} (hL' : L' = residueScale n h r ((b : ℤ) - 1 - j))
    {s : ℕ} (hs : 1 ≤ s) (ht : s < soTop n L' ((J : ℤ) * h)) :
    ∃ a : ℕ, a ≤ b - 1 ∧ soScale n L' L ((J : ℤ) * h) s = residueScale n h r a := by
  set w := (J : ℤ) * h with hw
  have hw0 : 0 < w := mul_pos (by omega) (by omega)
  have hwL : w ≤ L' - (n + 2) := by
    have := mul_le_mul_of_nonneg_right (show (J : ℤ) ≤ (b : ℤ) - 1 - j by omega)
      (Int.natCast_nonneg h)
    rw [hL', residueScale, hw]
    omega
  set k : ℤ := (soTop n L' w : ℤ) - 1 - s with hk
  have hk0 : 0 ≤ k := by omega
  set a : ℤ := (b : ℤ) - 1 - j - k * J with ha
  have he : soScale n L' L w s = residueScale n h r a := by
    rw [soScale_of_lt hs ht, ← hk, hL', residueScale, residueScale, ha, hw]
    ring
  have hlow : n + 2 + w ≤ soScale n L' L w s := by
    have h1 := (soScale_one (L := L) hw0 hwL).1
    have : soScale n L' L w 1 ≤ soScale n L' L w s := by
      rw [soScale_of_lt le_rfl (by omega), soScale_of_lt hs ht, Nat.cast_one, ← hk]
      have := mul_le_mul_of_nonneg_right (show k ≤ (soTop n L' w : ℤ) - 1 - 1 by omega) hw0.le
      omega
    omega
  have ha0 : 0 ≤ a := by
    by_contra! hneg
    have := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) (Int.natCast_nonneg h)
    rw [he, residueScale] at hlow
    omega
  refine ⟨a.toNat, ?_, by rw [Int.toNat_of_nonneg ha0, he]⟩
  have := mul_nonneg hk0 (Int.natCast_nonneg J)
  omega

/-- **(e.so.mono)** (`11:119-121`): `S_p(L_{s-1}) ≤ 2 S_p(L_s)` for `1 ≤ s ≤ top`. -/
theorem so_mono (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p κ : ℝ)
    (r : Fin (blockLength κ M.gamma).toNat) {b j J : ℕ} (hJ : 1 ≤ J) (hb : J + j + 1 ≤ b)
    (hH : AlmostMonotone M n e e' p κ r 2 (b - 1)) {L' L : ℤ}
    (hL : L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1))
    (hL' : L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j))
    {s : ℕ} (hs : 1 ≤ s) (ht : s ≤ soTop n L' (J * blockLength κ M.gamma)) :
    structureFunction M n e e' p (soScale n L' L (J * blockLength κ M.gamma) (s - 1)) ≤
      2 * structureFunction M n e e' p (soScale n L' L (J * blockLength κ M.gamma) s) := by
  obtain ⟨h, hh⟩ : ∃ h : ℕ, blockLength κ M.gamma = h :=
    ⟨_, (Int.toNat_of_nonneg (by have := r.2; omega)).symm⟩
  obtain ⟨k, hk, hr⟩ : ∃ k : ℕ, (r : ℕ) = k ∧ k < h :=
    ⟨_, rfl, lt_of_lt_of_eq r.2 (by rw [hh, Int.toNat_natCast])⟩
  rw [hk] at hL hL'
  rw [hh] at hL hL' ht ⊢
  have hH' : ∀ a a' : ℕ, a ≤ a' → a' ≤ b - 1 →
      structureFunction M n e e' p (residueScale n h k a) ≤
        2 * structureFunction M n e e' p (residueScale n h k a') ∧
      structureFunction M n e e' p (n + 2) ≤
        2 * structureFunction M n e e' p (residueScale n h k a') := fun a a' h1 h2 ↦ by
    have := (hH a a' h1 h2).2.2
    rwa [hk, hh, ENNReal.ofReal_ofNat] at this
  set w := (J : ℤ) * h with hw
  have hw0 : 0 < w := mul_pos (by omega) (by omega)
  have hwL : w ≤ L' - (n + 2) := by
    have := mul_le_mul_of_nonneg_right (show (J : ℤ) ≤ (b : ℤ) - 1 - j by omega)
      (Int.natCast_nonneg h)
    rw [hL', residueScale, hw]
    omega
  have hscale : ∀ t, 1 ≤ t → t ≤ soTop n L' w →
      ∃ a : ℕ, a ≤ b - 1 ∧ soScale n L' L w t = residueScale n h k a := by
    intro t h1 h2
    rcases h2.lt_or_eq with h2 | rfl
    · exact soScale_eq_residueScale hr hJ hb hL' h1 h2
    · refine ⟨b - 1, le_rfl, ?_⟩
      rw [soScale_top, hL, show ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 by omega]
  obtain ⟨a', ha', he'⟩ := hscale s hs ht
  rcases hs.lt_or_eq with hs1 | rfl
  · obtain ⟨a, ha, he⟩ := hscale (s - 1) (by omega) (by omega)
    have hle : soScale n L' L w (s - 1) ≤ soScale n L' L w s := by
      rcases ht.lt_or_eq with ht | rfl
      · rw [soScale_sub hs1 ht]
        omega
      · rw [soScale_top, soScale_top_sub_one hw0 hwL, hL, hL', residueScale, residueScale]
        have := mul_le_mul_of_nonneg_right (show (b : ℤ) - 1 - j ≤ (b : ℤ) - 1 by omega)
          (Int.natCast_nonneg h)
        omega
    have haa : a ≤ a' := by
      rw [he, he', residueScale, residueScale] at hle
      exact_mod_cast le_of_mul_le_mul_right (show (a : ℤ) * h ≤ a' * h by omega)
        (show (0 : ℤ) < h by omega)
    rw [he, he']
    exact (hH' a a' haa ha').1
  · rw [Nat.sub_self, soScale_zero, he']
    exact (hH' a' a' le_rfl ha').2

/-! ### The windows -/

/-- The centre `x`, in units of `3^n`, of the window `x + □_l`, `x ∈ 3^{l-2}ℤ^d`, whose inner
cube contains the cell `3^n y + □_n` (`11:123`). -/
@[expose] def soCentre (n l : ℤ) (y : Fin d → ℤ) : Fin d → ℤ := fun i ↦
  3 ^ (l - 2 - n).toNat * ((y i + 3 ^ (l - 2 - n).toNat / 2) / 3 ^ (l - 2 - n).toNat)

private theorem so_mem_cellIndex_iff {n k : ℤ} (hk : n ≤ k) (z : Fin d → ℤ) :
    z ∈ cellIndex d n k ↔ ∀ i, |2 * z i| < (3 : ℤ) ^ (k - n).toNat := by
  have hn : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hscale : (3 : ℝ) ^ k = (3 : ℝ) ^ n * (3 : ℝ) ^ (k - n).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hk),
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_sub_cancel]
  rw [cellIndex, Set.mem_ofPred, mem_openCubeSet_originCube_iff]
  refine forall_congr' fun i ↦ ?_
  rw [neg_mul, ← abs_lt, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hn, hscale,
    mul_left_comm (1 / 2 : ℝ), mul_lt_mul_iff_right₀ hn, ← Int.cast_lt (R := ℝ)]
  push_cast
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  constructor <;> intro h <;> linarith only [h]

theorem soCentre_dvd (n l : ℤ) (y : Fin d → ℤ) (i : Fin d) :
    (3 : ℤ) ^ (l - 2 - n).toNat ∣ soCentre n l y i :=
  dvd_mul_right _ _

theorem sub_soCentre_mem {n l : ℤ} (hl : n + 2 ≤ l) (y : Fin d → ℤ) :
    y - soCentre n l y ∈ cellIndex d n (l - 2) := by
  refine (so_mem_cellIndex_iff (by omega) _).2 fun i ↦ ?_
  rw [Pi.sub_apply, soCentre]
  have hodd : Odd ((3 : ℤ) ^ (l - 2 - n).toNat) := (show Odd (3 : ℤ) by decide).pow
  set N := (3 : ℤ) ^ (l - 2 - n).toNat
  have hN : 0 < N := by positivity
  have h1 := Int.mul_ediv_add_emod (y i + N / 2) N
  have h2 := Int.emod_nonneg (y i + N / 2) hN.ne'
  have h3 := Int.emod_lt_of_pos (y i + N / 2) hN
  have h4 := Int.odd_iff.1 hodd
  rw [abs_lt]
  omega

theorem soCentre_eq {n l : ℤ} (hl : n + 2 ≤ l) {x y : Fin d → ℤ}
    (hx : ∀ i, (3 : ℤ) ^ (l - 2 - n).toNat ∣ x i) (hy : y - x ∈ cellIndex d n (l - 2)) :
    soCentre n l y = x := by
  funext i
  have h1 := (so_mem_cellIndex_iff (by omega) _).1 (sub_soCentre_mem hl y) i
  have h2 := (so_mem_cellIndex_iff (by omega) _).1 hy i
  rw [Pi.sub_apply, abs_lt] at h1 h2
  refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd
    (dvd_sub (soCentre_dvd n l y i) (hx i)) (abs_lt.2 ?_))
  omega

/-- The window `V_k(y)` is a subcube of the window `V_l(y)`. -/
theorem soCentre_sub_mem {n k l : ℤ} (hk : n + 2 ≤ k) (hkl : k ≤ l) (y : Fin d → ℤ) :
    soCentre n k y - soCentre n l y ∈ subcubeIndex d n (k - 2) (l - 2) := by
  have hdvd : ∀ (z : Fin d → ℤ) i,
      (3 : ℤ) ^ (k - 2 - n).toNat ∣ soCentre n l z i := fun z i ↦
    (pow_dvd_pow 3 (by omega)).trans (soCentre_dvd n l z i)
  have h : soCentre n k y - soCentre n l (soCentre n k y) ∈ subcubeIndex d n (k - 2) (l - 2) :=
    ⟨fun i ↦ dvd_sub (soCentre_dvd n k y i) (hdvd _ i), sub_soCentre_mem (hk.trans hkl) _⟩
  have he : soCentre n l y = soCentre n l (soCentre n k y) :=
    soCentre_eq (hk.trans hkl) (soCentre_dvd n l _)
      (sub_mem_cellIndex (by omega) (sub_soCentre_mem hk y) h)
  rwa [he]

/-! ### The objects -/

/-- `η_{s,y} = Qᵗ_{V_s(y),y} e'`, at the scale `l = L_s` (`11:127`). -/
@[expose] noncomputable def soEta [NeZero d] (M : ABKModel d) {n l : ℤ} (hl : n + 2 ≤ l)
    (e' : Vec d) (y : Fin d → ℤ) (ω : ℤ → ShellField d) : Vec d :=
  matVecMul (matTranspose (cellMatrix M.nu_pos hl (sub_soCentre_mem hl y) ω)) e'

theorem soFresh_domain {n k l : ℤ} (hk : n + 2 ≤ k) (hkl : k ≤ l) (y : Fin d → ℤ) :
    MeasurableSet (cube (latticePt n (soCentre n k y)) (k - 2)) ∧
      cube (latticePt n (soCentre n k y)) (k - 2) ⊆ cube (latticePt n (soCentre n l y)) l ∧
      0 < volume (cube (latticePt n (soCentre n k y)) (k - 2)) :=
  subcube_subset_cube (by omega) hkl (soCentre_sub_mem hk hkl y)

/-- `T_s = T_{V_s(y), L_s - L_{s-1}}(I_{V_{s-1}(y)})`, at `(k, l) = (L_{s-1}, L_s)`
(`11:129`). -/
@[expose] noncomputable def soFresh (M : ABKModel d) {n k l : ℤ} (hk : n + 2 ≤ k) (hkl : k ≤ l)
    (y : Fin d → ℤ) (ω : ℤ → ShellField d) : Mat d :=
  freshMatrix M (latticePt n (soCentre n l y)) l (l - k).toNat
    (cube (latticePt n (soCentre n k y)) (k - 2)) (soFresh_domain hk hkl y) ω

/-- `r_{s,y} = η_{s,y} - (I + T_s)ᵗ η_{s-1,y}`, at `(k, l) = (L_{s-1}, L_s)` (`11:129`). -/
@[expose] noncomputable def soRem [NeZero d] (M : ABKModel d) {n k l : ℤ} (hk : n + 2 ≤ k)
    (hkl : k ≤ l) (e' : Vec d) (y : Fin d → ℤ) (ω : ℤ → ShellField d) : Vec d :=
  soEta M (hk.trans hkl) e' y ω -
    matVecMul (matTranspose (1 + soFresh M hk hkl y ω)) (soEta M hk e' y ω)

/-- `Aᵗe' - Cᵗ(Bᵗe') = (A - BC)ᵗe'`: the remainder is the transposed defect applied to `e'`. -/
theorem so_transpose_defect (A B C : Mat d) (e' : Vec d) :
    matVecMul (matTranspose A) e' - matVecMul (matTranspose C) (matVecMul (matTranspose B) e') =
      matVecMul (matTranspose (A - B * C)) e' := by
  have h : matTranspose (A - B * C) = matTranspose A - matTranspose C * matTranspose B :=
    (Matrix.transpose_sub _ _).trans (congrArg _ (Matrix.transpose_mul B C))
  rw [h]
  exact ((Matrix.sub_mulVec _ _ e').trans (congrArg _ (Matrix.mulVec_mulVec e' _ _).symm)).symm

/-- `Υ_s`: `1` for `s < top` and `e^{2|P_i - I| + |T_z|}` for `s = top` (`11:137`). -/
@[expose] noncomputable def soUpsilon (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (top s : ℕ)
    (ω : ℤ → ShellField d) : ℝ :=
  if s < top then 1 else Real.exp (2 * matrixOperatorNorm (laggedFactor M hs i ω - 1) +
    matrixOperatorNorm (blockFresh M hs i ω))

/-- The lagged factor of a block is the product of the fresh factors of the last two steps of the
chain. -/
private theorem so_laggedFactor_eq [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {i : pairIndex d n L' L m} (y : pairCells d n L' i.1)
    (ω : ℤ → ShellField d) :
    laggedFactor M hs i ω = (1 + soFresh M hs.1 hs.2.1 y.1 ω) * (1 + blockFresh M hs i ω) := by
  have hz' : soCentre n L' y.1 = i.1.2 := by
    refine soCentre_eq hs.1 (fun k ↦ ?_) y.2
    have h1 := i.2.2.1 k
    have h2 := (pow_dvd_pow (3 : ℤ) (show (L' - 2 - n).toNat ≤ (L - 2 - n).toNat by
      have := hs.2.1
      omega)).trans (i.2.1.1 k)
    simpa using dvd_add h1 h2
  have hz : soCentre n L y.1 = i.1.1 :=
    soCentre_eq (hs.1.trans hs.2.1) i.2.1.1
      (sub_mem_cellIndex (by have := hs.2.1; omega) y.2 i.2.2)
  have hfresh : ∀ (z z₁ w w₁ : Fin d → ℤ) (_ : z = z₁) (_ : w = w₁) (g : ℕ) h h₁,
      freshMatrix M (latticePt n z) L g (cube (latticePt n w) (L' - 2)) h ω =
        freshMatrix M (latticePt n z₁) L g (cube (latticePt n w₁) (L' - 2)) h₁ ω := by
    rintro z _ w _ rfl rfl g h h₁
    rfl
  rw [laggedFactor, soFresh]
  exact congrArg (fun T ↦ (1 + T) * (1 + blockFresh M hs i ω))
    (hfresh _ _ _ _ hz.symm hz'.symm _ _ _)

/-- **(e.so.top) for vectors**: `(I + T_z)ᵗ w - P_iᵗ v = (I + T_z)ᵗ (w - (I + T)ᵗ v)`, where `T` is
the fresh matrix of the last step of the chain. -/
theorem so_top_of_vectors [NeZero d] (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) {i : pairIndex d n L' L m} (y : pairCells d n L' i.1)
    (ω : ℤ → ShellField d) (w v : Vec d) :
    matVecMul (matTranspose (1 + blockFresh M hs i ω)) w -
        matVecMul (matTranspose (laggedFactor M hs i ω)) v =
      matVecMul (matTranspose (1 + blockFresh M hs i ω))
        (w - matVecMul (matTranspose (1 + soFresh M hs.1 hs.2.1 y.1 ω)) v) := by
  rw [so_laggedFactor_eq M hs y ω]
  change Matrix.mulVec (Matrix.transpose _) w - Matrix.mulVec (Matrix.transpose _) v =
    Matrix.mulVec (Matrix.transpose _) (w - Matrix.mulVec (Matrix.transpose _) v)
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.transpose_mul]

/-- **(e.so.top)** (`11:132-134`): `r^v_y = (I + T_z)ᵗ r_{top,y}`, where `L_{top-1} = L'` and
`L_top = L`. -/
theorem so_top [NeZero d] (M : ABKModel d) {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (e' : Vec d) {i : pairIndex d n L' L m} (y : pairCells d n L' i.1)
    (ω : ℤ → ShellField d) :
    obsRemV M hs e' y ω = matVecMul (matTranspose (1 + blockFresh M hs i ω))
      (soRem M hs.1 hs.2.1 e' y.1 ω) := by
  have hz' : soCentre n L' y.1 = i.1.2 := by
    refine soCentre_eq hs.1 (fun k ↦ ?_) y.2
    have h1 := i.2.2.1 k
    have h2 := (pow_dvd_pow (3 : ℤ) (show (L' - 2 - n).toNat ≤ (L - 2 - n).toNat by
      have := hs.2.1
      omega)).trans (i.2.1.1 k)
    simpa using dvd_add h1 h2
  have hz : soCentre n L y.1 = i.1.1 :=
    soCentre_eq (hs.1.trans hs.2.1) i.2.1.1
      (sub_mem_cellIndex (by have := hs.2.1; omega) y.2 i.2.2)
  have hcell : ∀ {l : ℤ} (hl : n + 2 ≤ l) {z z₁ : Fin d → ℤ} (_ : z = z₁)
      (h : y.1 - z ∈ cellIndex d n (l - 2)) (h₁ : y.1 - z₁ ∈ cellIndex d n (l - 2)),
      cellMatrix M.nu_pos hl h ω = cellMatrix M.nu_pos hl h₁ ω := by
    rintro l hl z z₁ rfl h h₁
    rfl
  have hP := so_laggedFactor_eq M hs y ω
  have hchild : childCell M hs y ω = cellMatrix M.nu_pos (hs.1.trans hs.2.1)
      (sub_soCentre_mem (hs.1.trans hs.2.1) y.1) ω := hcell _ hz.symm _ _
  have hgrand : grandCell M hs y ω =
      cellMatrix M.nu_pos hs.1 (sub_soCentre_mem hs.1 y.1) ω := hcell _ hz'.symm _ _
  have htr : ∀ A B : Mat d, matTranspose (A * B) = matTranspose B * matTranspose A :=
    Matrix.transpose_mul
  have hsub : ∀ A B : Mat d, matTranspose (A - B) = matTranspose A - matTranspose B :=
    Matrix.transpose_sub
  have hmv : ∀ (A B : Mat d) (v : Vec d), matVecMul (A * B) v = matVecMul A (matVecMul B v) :=
    fun A B v ↦ (Matrix.mulVec_mulVec v A B).symm
  have hsubv : ∀ (A B : Mat d) (v : Vec d),
      matVecMul (A - B) v = matVecMul A v - matVecMul B v := fun A B v ↦ Matrix.sub_mulVec A B v
  have hvsub : ∀ (A : Mat d) (u v : Vec d),
      matVecMul A (u - v) = matVecMul A u - matVecMul A v := fun A u v ↦ Matrix.mulVec_sub A u v
  rw [obsRemV, remainderV, hP, hchild, hgrand, soRem, soEta, soEta, hsub, hsubv, hvsub]
  simp only [htr, hmv]

end AnomalousScaling.SecondOrder
