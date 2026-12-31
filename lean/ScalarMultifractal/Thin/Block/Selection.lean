module

public import ScalarMultifractal.Thin.Block.Event
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.ShellFields
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import IntermittentField.Exponents.Quenched.Cells
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.Thin.Block.Geometry

/-! # The cells selected on the event of a block (Lemma 9.6)

Source: `sections/09-thin.tex:80`. On `𝖡(I)`, for each of the two exponents `σ`, at least `48βn'` cells
`Q` in the middle thirds of tiles with energy in the band satisfy (ii) and (iii). The energy of the
remainder `u - v` is large on few of them, and for the others the energy of `u` on `Q` is
comparable with `P w`, with `w` in the band `(e^{(σ-θ)L}, e^{(σ+θ)L})`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ} {ι : Type} [Fintype ι]

/-! ### Counting -/

/-- The number of cells of a set of tiles. -/
theorem card_image_fine {n k r m : ℤ} (hnk : n ≤ k) (hkr : k ≤ r) (hm : m ≤ k)
    {T : Finset (Fin d → ℤ)} (hT : T ⊆ cellFin d k r) :
    ((T ×ˢ cellFin d n m).image fun p ↦ crvar2Fine n k p.1 p.2).card =
      T.card * (cellFin d n m).card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  intro p hp p' hp' h
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hp
  obtain ⟨h₃, h₄⟩ := Finset.mem_product.1 hp'
  obtain ⟨h₅, h₆⟩ := fine_inj hnk hkr (mem_cellFin.1 (hT h₁)) (IntermittentField.quenched_cellIndex_mono hm (mem_cellFin.1 h₂))
    (mem_cellFin.1 (hT h₃)) (IntermittentField.quenched_cellIndex_mono hm (mem_cellFin.1 h₄)) h
  exact Prod.ext h₅ h₆

theorem card_cells_mul (d : ℕ) {n k r : ℤ} (hnk : n ≤ k) (hkr : k ≤ r) :
    (cellFin d k r).card * (cellFin d n k).card = (cellFin d n r).card := by
  rw [card_cellFin d hnk, card_cellFin d hkr, card_cellFin d (hnk.trans hkr), ← pow_add, ← mul_add]
  congr 2
  omega

/-- The Markov inequality for a finite sum. -/
theorem card_filter_lt_le {α : Type*} (s : Finset α) {f : α → ℝ} (hf : ∀ y ∈ s, 0 ≤ f y)
    {τ F β : ℝ} (hτ : 0 < τ) (hsum : ∑ y ∈ s, f y = s.card * F) (hF : F ≤ β * τ) :
    ((s.filter fun y ↦ τ < f y).card : ℝ) ≤ β * s.card := by
  have h : ((s.filter fun y ↦ τ < f y).card : ℝ) * τ ≤ ∑ y ∈ s, f y := by
    rw [← nsmul_eq_mul]
    exact (Finset.card_nsmul_le_sum _ _ _ fun y hy ↦ (Finset.mem_filter.1 hy).2.le).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y hy _ ↦ hf y hy)
  rw [hsum] at h
  refine le_of_mul_le_mul_right (h.trans ?_) hτ
  exact (mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg _)).trans_eq (by ring)

/-- **The cells selected by (i), (ii) and (iii).** -/
theorem exists_good_cells {M : ABKModel d} {γ : ℝ} {b : ℕ} {t θ L B w β : ℝ} {X : Finset ℝ}
    {N : Finset (ι → Vec d)} {x : Vec d} {r s : ℤ} (hs : s + (b + 3 : ℕ) ≤ r)
    {ω : ℤ → ShellField d}
    (hω : ω ∈ blockEvent M γ b t θ L B (50 * 3 ^ d * β) w β X N x r s) {S : ι → Vec d} (hS : S ∈ N)
    {σ : ℝ} (hσ : σ ∈ X) :
    ∃ A ⊆ cellFin d s r, 48 * β * (cellFin d s r).card ≤ (A.card : ℝ) ∧ ∀ y ∈ A,
      CellTests γ M b t (x + latticePt s y) s (r + 2) ω ∧
      ∃ c ∈ cellIndex d (s + (b + 3 : ℕ)) r, ∃ a ∈ cellIndex d s (s + (b + 2 : ℕ)),
        crvar2Fine s (s + (b + 3 : ℕ)) c a = y ∧
        bandCut σ θ L B S (cellTensor M x r (s + (b + 3 : ℕ)) c ω) ≠ 0 ∧
        MatrixChaos.frobNorm (cellTensor M x r s y ω - cellTensor M x r (s + (b + 3 : ℕ)) c ω) ≤ w := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := hω
  have hsk : s ≤ s + (b + 3 : ℕ) := by omega
  have hsm : s ≤ s + (b + 2 : ℕ) := by omega
  have hmk : s + (b + 2 : ℕ) ≤ s + (b + 3 : ℕ) := by omega
  set k : ℤ := s + (b + 3 : ℕ) with hk
  set m : ℤ := s + (b + 2 : ℕ) with hm
  let T := (cellFin d k r).filter fun c ↦ bandCut σ θ L B S (cellTensor M x r k c ω) ≠ 0
  have hT : T ⊆ cellFin d k r := Finset.filter_subset _ _
  have hTcard : 50 * 3 ^ d * β * (cellFin d k r).card ≤ (T.card : ℝ) := by
    refine (h₁ S hS σ hσ).trans ?_
    rw [← Finset.sum_filter_ne_zero]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun c _ ↦ bandCut_le_one ..).trans_eq ?_
    rw [nsmul_eq_mul, mul_one]
  let A₀ := (T ×ˢ cellFin d s m).image fun p ↦ crvar2Fine s k p.1 p.2
  have hA₀ : 50 * β * (cellFin d s r).card ≤ (A₀.card : ℝ) := by
    have hc : ((cellFin d s r).card : ℝ) =
        (cellFin d k r).card * (3 ^ d * (cellFin d s m).card) := by
      rw [← card_cells_mul d hsk hs, card_cellFin d hsk, card_cellFin d hsm]
      push_cast
      rw [← pow_add, show (k - s).toNat = (m - s).toNat + 1 by omega, mul_add, mul_one,
        add_comm d]
    rw [card_image_fine hsk hs hmk hT, hc, Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hTcard (Nat.cast_nonneg _))
    ring
  let F₁ := (cellFin d s r).filter fun y ↦ w < MatrixChaos.frobNorm
      (cellTensor M x r s y ω - tileTensor M x r s b y ω)
  let F₂ := (cellFin d s r).filter fun y ↦ ¬CellTests γ M b t (x + latticePt s y) s (r + 2) ω
  have hA₀sub : A₀ ⊆ cellFin d s r := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.1 hp
    exact mem_cellFin.2 (fine_mem hsk hs (mem_cellFin.1 (hT hp₁))
      (IntermittentField.quenched_cellIndex_mono hmk (mem_cellFin.1 hp₂)))
  refine ⟨(A₀ \ F₁) \ F₂, Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hA₀sub), ?_, ?_⟩
  · have c₁ : A₀.card ≤ (A₀ \ F₁).card + F₁.card := by
      have := Finset.le_card_sdiff F₁ A₀; omega
    have c₂ : (A₀ \ F₁).card ≤ ((A₀ \ F₁) \ F₂).card + F₂.card := by
      have := Finset.le_card_sdiff F₂ (A₀ \ F₁); omega
    have c₁' : (A₀.card : ℝ) ≤ (A₀ \ F₁).card + F₁.card := by exact_mod_cast c₁
    have c₂' : ((A₀ \ F₁).card : ℝ) ≤ ((A₀ \ F₁) \ F₂).card + F₂.card := by exact_mod_cast c₂
    have h₂' : (F₁.card : ℝ) ≤ β * (cellFin d s r).card := h₂
    have h₃' : (F₂.card : ℝ) ≤ β * (cellFin d s r).card := h₃
    linarith only [c₁', c₂', h₂', h₃', hA₀]
  · intro y hy
    obtain ⟨hy, hy₂⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨hy, hy₁⟩ := Finset.mem_sdiff.1 hy
    have hyr := hA₀sub hy
    refine ⟨not_not.1 fun h ↦ hy₂ (Finset.mem_filter.2 ⟨hyr, h⟩), ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.1 hp
    refine ⟨p.1, mem_cellFin.1 (hT hp₁), p.2, mem_cellFin.1 hp₂, rfl, (Finset.mem_filter.1 hp₁).2, ?_⟩
    have h := not_lt.1 fun h ↦ hy₁ (Finset.mem_filter.2 ⟨hyr, h⟩)
    rwa [tileTensor_eq M x (IntermittentField.quenched_cellIndex_mono hmk (mem_cellFin.1 hp₂))] at h

/-! ### Averages over the cells -/

/-- The energies of the cells of scale `n` of `x + □_r` sum to their number times that of `x + □_r`. -/
theorem sum_energyOn_cells {n r : ℤ} (hn : n ≤ r) (x : Vec d) (ν : ℝ) {G : ι → Vec d → Vec d}
    (hG : ∀ a, MemVectorL2 (cube x r) (G a)) :
    ∑ y ∈ cellFin d n r, energyOn ν (cube (x + latticePt n y) n) G =
      (cellFin d n r).card * energyOn ν (cube x r) G := by
  have hc : ((cellFin d n r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_cellFin_pos d hn).ne'
  simp only [energyOn]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h := volumeAverage_cube_eq_cellAvg hn x ((compare_integrable_vecNormSq (hG a)).const_mul ν)
  have h' := cellAvg_eq_sum n r fun y ↦ volumeAverage (cube (x + latticePt n y) n)
    fun z ↦ ν * vecNormSq (G a z)
  rw [h.trans h', mul_div_cancel₀ _ hc]

/-- The energy of a cube in terms of that of a larger cube of the next scale. -/
theorem energyOn_le_three_pow {ν : ℝ} (hν : 0 ≤ ν) {y z : Vec d} {k : ℤ}
    (h : cube y k ⊆ cube z (k + 1)) {G : ι → Vec d → Vec d}
    (hG : ∀ a, MemVectorL2 (cube z (k + 1)) (G a)) :
    energyOn ν (cube y k) G ≤ 3 ^ d * energyOn ν (cube z (k + 1)) G := by
  have hv (y : Vec d) (k : ℤ) : (volume (cube y k)).toReal = ((3 : ℝ) ^ k) ^ d := by
    rw [volume_cube, cubeVolume_eq_pow_scale]; rfl
  rw [energyOn, energyOn, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ compare_volumeAverage_le h (hv y k).ge (by positivity)
    (hv z (k + 1)).le (le_of_eq ?_) (by positivity)
    (fun x ↦ mul_nonneg hν (vecNormSq_nonneg _)) ((compare_integrable_vecNormSq (hG a)).const_mul ν) ?_
  · rw [zpow_add_one₀ (by norm_num), mul_pow, mul_comm]
  · rw [cube, measure_vadd]
    exact (isBounded_openCubeSet _).measure_lt_top.ne

/-- `D_T(u) ≤ 2 D_T(v) + 2 D_T(u - v)`. -/
theorem energyOn_le_two_add {ν : ℝ} (hν : 0 ≤ ν) {T : Set (Vec d)} {G H : ι → Vec d → Vec d}
    (hG : ∀ a, MemVectorL2 T (G a)) (hH : ∀ a, MemVectorL2 T (H a)) :
    energyOn ν T G ≤ 2 * energyOn ν T H + 2 * energyOn ν T fun a y ↦ G a y - H a y := by
  simp only [energyOn]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ ↦ average_energy_le_two_add hν (hG a) (hH a)

theorem energyOn_sub_comm (ν : ℝ) (T : Set (Vec d)) (G H : ι → Vec d → Vec d) :
    (energyOn ν T fun a y ↦ G a y - H a y) = energyOn ν T fun a y ↦ H a y - G a y := by
  have h (u v : Vec d) : vecNormSq (u - v) = vecNormSq (v - u) := by
    simp only [vecNormSq, vecDot, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [energyOn, h]

/-! ### The band for all slope families -/

/-- If the energy of a tile in the direction of a member of the net is in the band of width `3θ/4`,
then its energy in the nearby direction is in the band of width `θ`. -/
theorem band_of_net {S S' : ι → Vec d} (hS : slopeSq S = 1) (hS' : slopeSq S' = 1) {η B θ L σ : ℝ}
    (hη0 : 0 ≤ η) (hη : ∑ a, vecNorm (S a - S' a) ≤ η) (hB : 0 < B) (hθL : 0 < θ * L)
    (hsmall : 4 * B * η ≤ (1 - Real.exp (-(θ * L / 4))) * Real.exp ((σ - 3 * θ / 4) * L)) {Y : Mat d}
    (hY : bandCut σ θ L B S' Y ≠ 0) :
    Real.exp ((σ - θ) * L) < quadForm S Y ∧ quadForm S Y < Real.exp ((σ + θ) * L) := by
  obtain ⟨h₁, h₂, h₃⟩ := of_bandCut_ne_zero hθL hB hY
  have h := (abs_quadForm_sub_le (vecNorm_le_one_of_slopeSq_eq_one hS)
    (vecNorm_le_one_of_slopeSq_eq_one hS') hη Y).trans
      (show 2 * MatrixChaos.frobNorm Y * η ≤ 4 * B * η from
        mul_le_mul_of_nonneg_right (by linarith only [h₃]) hη0)
  have h := abs_le.1 (h.trans hsmall)
  set e := Real.exp (-(θ * L / 4)) with he
  have he0 : 0 < e := Real.exp_pos _
  have e₁ : Real.exp ((σ - θ) * L) = e * Real.exp ((σ - 3 * θ / 4) * L) := by
    rw [he, ← Real.exp_add]; congr 1; ring
  have e₂ : Real.exp ((σ + 3 * θ / 4) * L) = e * Real.exp ((σ + θ) * L) := by
    rw [he, ← Real.exp_add]; congr 1; ring
  have e₃ : Real.exp ((σ - 3 * θ / 4) * L) ≤ e * Real.exp ((σ + θ) * L) := by
    rw [← e₂]; exact Real.exp_le_exp.2 (by linarith only [hθL])
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hθL])
  constructor
  · rw [e₁]; linarith only [h.1, h₁]
  · have h₄ := mul_le_mul_of_nonneg_left e₃ (sub_nonneg.2 he1)
    rw [e₂] at h₂
    have h₅ : 0 ≤ (1 - e) ^ 2 * Real.exp ((σ + θ) * L) := by positivity
    linarith only [h.2, h₂, h₄, h₅]

end ScalarMultifractal.Thin.Block
