module

public import QuenchedIntermittency.Lower.Cells.Good
public import QuenchedIntermittency.Lower.Cells.Index
public import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Compare.OffGrid

/-! # The far cells carry the window observables (`05-lower.tex:20`, (e.low.cells))

If (B2) holds for `Q` and `J`, and `v` solves `-∇·a_{l+2}∇v = ∇·g_K` in the window `W_K` of every far
cell `K` (that is, `(v|_{W_K}, g_K)` is an admissible pair of AZ Definition 8.1), then the average of
`|(∇v)_{Q'}|^p` over `𝒞_n(𝒪^far_{Q,J})` is at most `d^{p/2} K₂^p 𝒩^p 𝒮_p(l+2; n)`, where `𝒩` bounds the
normalized sizes `𝒩_{W_K}(v; g_K)` (the `p`-th power form of (e.low.cells), with `𝒩 = max_K 𝒩_{W_K}`). -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

private theorem lowCells_vecNorm_pow_le (y : Vec d) {p : ℝ} (hp : 0 < p) :
    Book.Ch02.vecNorm y ^ p ≤ Real.sqrt d ^ p * ∑ a : Fin d, |y a| ^ p := by
  obtain ⟨a₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun a ↦ |y a|)
    Finset.univ_nonempty
  have h1 : Book.Ch02.vecNorm y ≤ Real.sqrt d * |y a₀| := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    change Book.Ch02.vecNorm y ^ 2 ≤ _
    rw [Book.Ch02.vecNorm_sq_eq_vecNormSq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc vecNormSq y = ∑ i, |y i| ^ 2 := by
          unfold vecNormSq vecDot
          exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, pow_two]
      _ ≤ ∑ _i : Fin d, |y a₀| ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hmax i (Finset.mem_univ _)) 2
      _ = d * |y a₀| ^ 2 := by simp
  calc Book.Ch02.vecNorm y ^ p ≤ (Real.sqrt d * |y a₀|) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) h1 hp.le
    _ = Real.sqrt d ^ p * |y a₀| ^ p := Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a ↦ |y a| ^ p)
        (fun a _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ a₀)) (by positivity)

omit [NeZero d] in
theorem lowCells_avgVec_congr {U : Set (Vec d)} {f g : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict U] g) : volumeAverageVec U f = volumeAverageVec U g := by
  ext i
  unfold volumeAverageVec volumeAverage
  rw [integral_congr_ae (g := fun x ↦ g x i) (by filter_upwards [h] with x hx using by rw [hx])]

/-- On the cells of a far cell: the average of `|(∇v)_{Q'}|^p` over `𝒞_n(K)` is at most `d^{p/2}`
times the sum over `a` of the cell moments `𝒞_{w_K}(∇v)` in the directions `e_a`. -/
private theorem lowCells_avg_cell_le {n l : ℤ} (hn : n + 5 ≤ l) (u : Fin d → ℤ) {p : ℝ}
    (hp : 0 < p) (G : Vec d → Vec d) (v : H1Function (lowWindow l u).carrier)
    (hG : v.grad =ᵐ[volume.restrict (lowWindow l u).carrier] G) :
    (∑ᶠ z ∈ lowCellsOf n (l - 5) u,
        Book.Ch02.vecNorm (volumeAverageVec (cube (latticePt n z) n) G) ^ p) /
        (lowCellsOf n (l - 5) u).ncard ≤
      Real.sqrt d ^ p * ∑ a : Fin d,
        windowCellMoment n (Pi.single a 1) p (lowWindow l u) v.grad := by
  have hns : n ≤ l - 5 := by lia
  have hinj : Function.Injective fun z : Fin d → ℤ ↦ z + IntermittentField.dcScale n (l - 5) u :=
    add_left_injective _
  have hscale : (lowWindow l u).scale - 2 = l - 5 := by simp only [lowWindow]; ring
  have hfin := Weighted.finite_cellIndex_window (d := d) hns
  rw [lowCellsOf_eq_image hns, finsum_mem_image hinj.injOn, Set.ncard_image_of_injective _ hinj]
  simp only [windowCellMoment, hscale, ← Finset.sum_div]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp only [finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  have hz' : z ∈ cellIndex d n ((lowWindow l u).scale - 2) := by
    rw [hscale]; exact hfin.mem_toFinset.1 hz
  have hcell : rotCube ((lowWindow l u).rot : Mat d) ((lowWindow l u).centre + latticePt n z) n =
      cube (latticePt n (z + IntermittentField.dcScale n (l - 5) u)) n := by
    rw [latticePt_add_lowShift hns, show ((lowWindow l u).rot : Mat d) = 1 from rfl,
      compare_rotCube_one]
    rfl
  have hsub := cell_subset_carrier (n := n) (V := lowWindow l u) (by simp only [lowWindow]; lia) hz'
  have havg : volumeAverageVec (cube (latticePt n (z + IntermittentField.dcScale n (l - 5) u)) n) G =
      volumeAverageVec (rotCube ((lowWindow l u).rot : Mat d)
        ((lowWindow l u).centre + latticePt n z) n) v.grad := by
    rw [hcell]
    exact (lowCells_avgVec_congr (ae_restrict_of_ae_restrict_of_subset
      (hcell ▸ hsub) hG)).symm
  refine (lowCells_vecNorm_pow_le _ hp).trans_eq ?_
  rw [havg]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  have hrot : ((lowWindow l u).rot : Mat d) = 1 := rfl
  simp [hrot, vecDot, matVecMul, Matrix.one_apply, latticePt, Pi.single_apply]

omit [NeZero d] in
private theorem lowCells_cellAvg_eq (s : Set (Fin d → ℤ)) (F : (Fin d → ℤ) → ℝ) :
    cellAvg s (fun z ↦ F z) = (∑ᶠ z ∈ s, F z) / s.ncard := by
  rw [cellAvg, finsum_set_coe_eq_finsum_mem (f := F), Nat.card_coe_set_eq]

/-- The window observables of the far cells control the far average (the `p`-th power form of
(e.low.cells), `05-lower.tex:20`). -/
theorem lowCells_avg_le_of_pos (M : ABKModel d) (ω : ℤ → ShellField d) (e' : Vec d) {p : ℝ}
    (hp : 0 < p) {n l : ℤ} (hn : n + 5 ≤ l) (Cδ K2 : ℝ) (zQ uJ : Fin d → ℤ)
    (hB2 : LowBottomTwo M ω e' p n Cδ K2 l (by lia) zQ uJ) (G : Vec d → Vec d) (Nmax : ℝ≥0∞)
    (hK : ∀ u ∈ lowFarIndex l zQ uJ,
      ∃ (v : H1Function (lowWindow l u).carrier) (g : Vec d → Vec d),
        IsAdmissiblePair (lowWindow l u) (coeffField M.nu (l + 2) ω) v g ∧
        v.grad =ᵐ[volume.restrict (lowWindow l u).carrier] G ∧
        normalizedSize (sigmaBar M) Cδ (l - 3) (lowWindow l u).carrier v.toFun g ≤ Nmax) :
    ENNReal.ofReal (cellAvg {z | latticePt n z ∈ lowFarRegion l zQ uJ} fun z ↦
        Book.Ch02.vecNorm (volumeAverageVec (cube (latticePt n z) n) G) ^ p) ≤
      ENNReal.ofReal (Real.sqrt d ^ p * K2 ^ p) * Nmax ^ p *
        structureFn M e' p (l + 2) n (by lia) := by
  set far := lowFarIndex l zQ uJ with hfardef
  have hfar : far.Finite := (lowCellsOf_finite (n := l - 5) (s := l) (by lia) zQ).subset
    fun u hu ↦ hu.1
  have hreg : {z | latticePt n z ∈ lowFarRegion l zQ uJ} = ⋃ u ∈ far, lowCellsOf n (l - 5) u := by
    ext z
    simp [lowFarRegion, lowCellsOf, hfardef]
  rw [hreg, lowCells_cellAvg_eq _ (fun z ↦
    Book.Ch02.vecNorm (volumeAverageVec (cube (latticePt n z) n) G) ^ p),
    lowCellsOf_avg (by lia) hfar]
  -- the bound for one far cell
  have hcell : ∀ u ∈ far, ENNReal.ofReal ((∑ᶠ z ∈ lowCellsOf n (l - 5) u,
      Book.Ch02.vecNorm (volumeAverageVec (cube (latticePt n z) n) G) ^ p) /
        (lowCellsOf n (l - 5) u).ncard) ≤
      ENNReal.ofReal (Real.sqrt d ^ p) * Nmax ^ p * lowFlatSum M ω Cδ n p l u := by
    intro u hu
    obtain ⟨v, g, hadm, hG, hN⟩ := hK u hu
    refine (ENNReal.ofReal_le_ofReal (lowCells_avg_cell_le hn u hp G v hG)).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc, lowFlatSum, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun a _ ↦ windowCellMoment_nonneg _ _ _ _ _]
    refine mul_le_mul_right (Finset.sum_le_sum fun a _ ↦ ?_) _
    have hUE : IsUniformlyElliptic (lowWindow l u).carrier (coeffField M.nu (l + 2) ω) :=
      coeffField_isUniformlyElliptic M.nu_pos _ ω (rotCube_isDomain (lowWindow l u).rot.2 _ _).2.1
    have he : (Pi.single a 1 : Vec d) ≠ 0 := fun h ↦ by
      simpa using congrFun h a
    refine (ofReal_windowCellMoment_le_maximalObservable (sigmaBar M) Cδ he hp
      (by simp only [lowWindow]; lia) hUE hadm).trans ?_
    refine mul_le_mul' (ENNReal.rpow_le_rpow hN hp.le) ?_
    exact Finset.le_sup (f := fun l' ↦ maximalObservable (sigmaBar M) Cδ n (Pi.single a 1) p
      (lowWindow l u) (coeffField M.nu l' ω)) (Finset.mem_Icc.2 ⟨by simp only [lowWindow]; lia,
        le_rfl⟩)
  rcases Nat.eq_zero_or_pos far.ncard with h0 | hpos
  · simp [h0]
  have hposR : (0 : ℝ) < far.ncard := by exact_mod_cast hpos
  have hnn : ∀ u ∈ hfar.toFinset, 0 ≤ (∑ᶠ z ∈ lowCellsOf n (l - 5) u,
      Book.Ch02.vecNorm (volumeAverageVec (cube (latticePt n z) n) G) ^ p) /
        (lowCellsOf n (l - 5) u).ncard := fun u _ ↦
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)
  rw [ENNReal.ofReal_div_of_pos hposR, ENNReal.ofReal_natCast,
    finsum_mem_eq_finite_toFinset_sum _ hfar, ENNReal.ofReal_sum_of_nonneg hnn]
  calc (∑ u ∈ hfar.toFinset, ENNReal.ofReal ((∑ᶠ z ∈ lowCellsOf n (l - 5) u,
          Book.Ch02.vecNorm (volumeAverageVec (cube (latticePt n z) n) G) ^ p) /
          (lowCellsOf n (l - 5) u).ncard)) / far.ncard
      ≤ (∑ u ∈ hfar.toFinset, ENNReal.ofReal (Real.sqrt d ^ p) * Nmax ^ p *
          lowFlatSum M ω Cδ n p l u) / far.ncard :=
        ENNReal.div_le_div_right (Finset.sum_le_sum fun u hu ↦ hcell u (hfar.mem_toFinset.1 hu)) _
    _ = ENNReal.ofReal (Real.sqrt d ^ p) * Nmax ^ p *
          ((∑ᶠ u ∈ far, lowFlatSum M ω Cδ n p l u) / far.ncard) := by
        rw [← Finset.mul_sum, mul_div_assoc, finsum_mem_eq_finite_toFinset_sum _ hfar]
    _ ≤ ENNReal.ofReal (Real.sqrt d ^ p) * Nmax ^ p *
          (ENNReal.ofReal (K2 ^ p) * structureFn M e' p (l + 2) n (by lia)) :=
        mul_le_mul' le_rfl hB2
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring

/-- The window observables of the far cells control the far average (the `p`-th power form of
(e.low.cells), `05-lower.tex:20`). -/
theorem lowCells_avg_le (M : ABKModel d) (ω : ℤ → ShellField d) (e' : Vec d) {p : ℝ}
    (hp : 2 ≤ p) {n l : ℤ} (hn : n + 5 ≤ l) (Cδ K2 : ℝ) (zQ uJ : Fin d → ℤ)
    (hB2 : LowBottomTwo M ω e' p n Cδ K2 l (by lia) zQ uJ) (G : Vec d → Vec d) (Nmax : ℝ≥0∞)
    (hK : ∀ u ∈ lowFarIndex l zQ uJ,
      ∃ (v : H1Function (lowWindow l u).carrier) (g : Vec d → Vec d),
        IsAdmissiblePair (lowWindow l u) (coeffField M.nu (l + 2) ω) v g ∧
        v.grad =ᵐ[volume.restrict (lowWindow l u).carrier] G ∧
        normalizedSize (sigmaBar M) Cδ (l - 3) (lowWindow l u).carrier v.toFun g ≤ Nmax) :
    ENNReal.ofReal (cellAvg {z | latticePt n z ∈ lowFarRegion l zQ uJ} fun z ↦
        Book.Ch02.vecNorm (volumeAverageVec (cube (latticePt n z) n) G) ^ p) ≤
      ENNReal.ofReal (Real.sqrt d ^ p * K2 ^ p) * Nmax ^ p *
        structureFn M e' p (l + 2) n (by lia) :=
  lowCells_avg_le_of_pos M ω e' (by linarith only [hp]) hn Cδ K2 zQ uJ hB2 G Nmax hK

end QuenchedIntermittency
