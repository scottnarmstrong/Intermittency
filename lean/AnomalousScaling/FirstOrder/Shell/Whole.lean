module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.FirstOrder.Shell.Forcing
import AnomalousScaling.FirstOrder.Shell.Glue
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# The forcing of one shell on the whole cube (`l.fo.shell`(b))

AZ Lemma `l.fo.shell`(b) (`sections/13-first-order.tex:73` and `:104`): `𝔊^V_k(φ)` has amplitude
`C σ⁻¹ 𝔰_k(V^{[k]}) B̄_φ` at the shell `k` on `V`. Each cell of `Q̃_k(V)` sees the cubes of
`Q̃_{k^+}(V)` which meet its neighbourhood, and each of those cubes is seen by boundedly many
cells.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling.TwoLevel (partitionForcing)
open scoped ENNReal Pointwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- A cube of scale at most `k+2` meets the neighbourhoods `Q^{[k]}` of boundedly many cells
`Q ∈ Q̃_k(V)`. -/
private theorem foShell_ncard_meets_le {k L : ℤ} (hLk : L ≤ k + 2) (xV c : Vec d) :
    {z : Fin d → ℤ |
      (cube c L ∩ foNbhd k (cube (xV + latticePt (k - 1) z) k)).Nonempty}.ncard ≤ 48 ^ d ∧
    {z : Fin d → ℤ |
      (cube c L ∩ foNbhd k (cube (xV + latticePt (k - 1) z) k)).Nonempty}.Finite := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (k - 1) := zpow_pos three_pos _
  have hbox := fo_finite_ncard_intBox (fun i ↦ (c i - xV i) / (3 : ℝ) ^ (k - 1) - 24) 48
  have hsub : {z : Fin d → ℤ |
      (cube c L ∩ foNbhd k (cube (xV + latticePt (k - 1) z) k)).Nonempty} ⊆
      {w : Fin d → ℤ | ∀ i, (c i - xV i) / (3 : ℝ) ^ (k - 1) - 24 < w i ∧
        (w i : ℝ) < (c i - xV i) / (3 : ℝ) ^ (k - 1) - 24 + (48 : ℕ)} := by
    rintro z ⟨p, hpu, a, ha, e, he, rfl⟩ i
    have h1 := (norm_le_pi_norm (a + e - c) i).trans_lt (mem_cube_iff_norm_sub_lt.1 hpu)
    have h2 := (norm_le_pi_norm (a - (xV + latticePt (k - 1) z)) i).trans_lt
      (mem_cube_iff_norm_sub_lt.1 ha)
    have h4 : -(3 : ℝ) ^ (k + 1) < e i ∧ e i < (3 : ℝ) ^ (k + 1) := he i (Set.mem_univ i)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at h1 h2
    rw [Pi.add_apply] at h1
    have e1 : (xV + latticePt (k - 1) z) i = xV i + (3 : ℝ) ^ (k - 1) * z i := rfl
    have ek : (3 : ℝ) ^ k = 3 * (3 : ℝ) ^ (k - 1) := by
      rw [mul_comm, ← zpow_add_one₀ (three_ne_zero' ℝ), sub_add_cancel]
    have ek1 : (3 : ℝ) ^ (k + 1) = 9 * (3 : ℝ) ^ (k - 1) := by
      rw [zpow_add_one₀ (three_ne_zero' ℝ), ek]
      ring
    have eL : (3 : ℝ) ^ L ≤ 27 * (3 : ℝ) ^ (k - 1) := by
      refine (zpow_le_zpow_right₀ (by norm_num) hLk).trans_eq ?_
      rw [show k + 2 = (k - 1) + 3 by ring, zpow_add₀ (three_ne_zero' ℝ), mul_comm]
      norm_num
    have ed : (c i - xV i) / (3 : ℝ) ^ (k - 1) * (3 : ℝ) ^ (k - 1) = c i - xV i :=
      div_mul_cancel₀ _ h3.ne'
    rw [e1, ek] at h2
    rw [ek1] at h4
    constructor
    · refine lt_of_mul_lt_mul_right ?_ h3.le
      rw [sub_mul, ed]
      linarith only [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2, eL, h3]
    · refine lt_of_mul_lt_mul_right ?_ h3.le
      push_cast
      rw [add_mul, sub_mul, ed]
      linarith only [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2, eL, h3]
  exact ⟨(Set.ncard_le_ncard hsub hbox.1).trans hbox.2, hbox.1.subset hsub⟩

/-- `|Q̃_L(V)| ≤ 3^d |Q̃_k(V)|` for `k ≤ L`. -/
private theorem foShell_ncard_le {k L mV : ℤ} (hk : k ≤ mV) (hkL : k ≤ L) (hL : L ≤ mV) :
    (foCentres d L mV).ncard ≤ 3 ^ d * (foCentres d k mV).ncard := by
  have h1 : (cellIndex d L mV).ncard ≤ (cellIndex d k mV).ncard := by
    have e : ∀ i ≤ mV, (cellIndex d i mV).ncard = 3 ^ (d * (mV - i).toNat) := fun i hi ↦ by
      rw [ncard_cellIndex_eq hi, descendantsAtScale_eq_descendantsAtDepth (originCube d mV)
        (by exact hi), descendantsAtDepth_card, pow_mul]
      rfl
    rw [e L hL, e k hk]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul le_rfl (by lia))
  have h2 : (cellIndex d k mV).ncard ≤ (foCentres d k mV).ncard :=
    Set.ncard_le_ncard_of_injOn (fun z ↦ (3 : ℤ) • z)
      (fun z hz ↦ (three_smul_mem_foCentres hk hz).1)
      (fun a _ b _ h ↦ smul_right_injective _ (three_ne_zero' ℤ) h) (finite_foCentres hk)
  exact (ncard_foCentres_le (d := d) hL).trans (Nat.mul_le_mul le_rfl (h1.trans h2))

/-- The local bounds `β_z` of the oscillations around the cells of `V`, with quadratic mean at
most `12^d B̄_φ`. -/
private theorem foShell_local_bounds (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (xV : Vec d) (mV k : ℤ) (hk : k ≤ mV) (φ : H1Function (cube xV mV)) :
    ∃ β : (Fin d → ℤ) → ℝ, (∀ z, 0 ≤ β z) ∧
      (∀ z ∈ foCentres d k mV, ∀ q ∈ foCubes xV mV k (xV + latticePt (k - 1) z) k,
        foOsc s q.1 q.2 φ.toFun ≤ ENNReal.ofReal (β z)) ∧
      (∑ᶠ z ∈ foCentres d k mV, β z ^ 2) / (foCentres d k mV).ncard ≤
        (12 ^ d * (foBbar s xV mV k φ.toFun).toReal) ^ 2 := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = foPlus mV k := ⟨_, rfl⟩
  have hLmV : L ≤ mV := hL ▸ min_le_right _ _
  have hkL : k ≤ L := hL ▸ le_min (by lia) hk
  have hLk : L ≤ k + 2 := hL ▸ min_le_left _ _
  have hPfin := finite_foCentres (d := d) hLmV
  have hZfin := finite_foCentres (d := d) hk
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin d → ℤ), P = hPfin.toFinset := ⟨_, rfl⟩
  have hPmem : ∀ u, u ∈ P ↔ u ∈ foCentres d L mV := fun u ↦ by rw [hP, hPfin.mem_toFinset]
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Fin d → ℤ), Z = hZfin.toFinset := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : (Fin d → ℤ) → ℝ,
      o = fun u ↦ (foOsc s (xV + latticePt (L - 1) u) L φ.toFun).toReal := ⟨_, rfl⟩
  have hfin : ∀ u ∈ P, foOsc s (xV + latticePt (L - 1) u) L φ.toFun ≠ ∞ := fun u hu ↦ by
    have hu' := (hPmem u).1 hu
    have hsub := foCentres_cube_subset hu' xV
    have hmem : (xV + latticePt (L - 1) u, L) ∈ foCubes xV mV k xV mV := by
      obtain ⟨p, hp⟩ := (compare_cube_domain (xV + latticePt (L - 1) u) L).2.1
      have h0 : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := zpow_pos three_pos _
      exact Or.inl ⟨hL, ⟨u, hu', rfl⟩, p, hp, p, hsub hp, 0,
        fun _ _ ↦ ⟨neg_lt_zero.2 h0, h0⟩, add_zero p⟩
    have hle : ∀ q ∈ foCubes xV mV k xV mV,
        foOsc s q.1 q.2 φ.toFun ≤ foB s xV mV k xV mV φ.toFun := fun q hq ↦
      le_iSup₂ (f := fun q (_ : q ∈ foCubes xV mV k xV mV) ↦ foOsc s q.1 q.2 φ.toFun) q hq
    have h : foOsc s (xV + latticePt (L - 1) u) L φ.toFun ≤ foB s xV mV k xV mV φ.toFun :=
      hle (xV + latticePt (L - 1) u, L) hmem
    exact ne_top_of_le_ne_top (foB_ne_top hs hs2 xV mV k xV mV φ) h
  obtain ⟨Meets, hMeets⟩ : ∃ Meets : (Fin d → ℤ) → (Fin d → ℤ) → Prop, Meets = fun z u ↦
      (cube (xV + latticePt (L - 1) u) L ∩
        foNbhd k (cube (xV + latticePt (k - 1) z) k)).Nonempty := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : (Fin d → ℤ) → ℝ,
      β = fun z ↦ Real.sqrt (∑ u ∈ P.filter (Meets z), o u ^ 2) := ⟨_, rfl⟩
  have hβ0 : ∀ z, 0 ≤ β z := fun z ↦ by
    rw [hβ]
    exact Real.sqrt_nonneg _
  have hβsq : ∀ z, β z ^ 2 = ∑ u ∈ P.filter (Meets z), o u ^ 2 := fun z ↦ by
    rw [hβ]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hosc : ∀ z ∈ foCentres d k mV, ∀ q ∈ foCubes xV mV k (xV + latticePt (k - 1) z) k,
      foOsc s q.1 q.2 φ.toFun ≤ ENNReal.ofReal (β z) := by
    rintro z _ ⟨q1, q2⟩ hq
    rcases hq with ⟨h2, ⟨u, hu, h1⟩, hmeet⟩ | h
    swap
    · exact absurd h.1 (lt_irrefl _)
    have h2' : q2 = L := h2.trans hL.symm
    have h1' : q1 = xV + latticePt (L - 1) u := by rw [← h2']; exact h1
    have huP : u ∈ P := (hPmem u).2 (h2' ▸ hu)
    have hm : Meets z u := by
      rw [hMeets]
      change (cube (xV + latticePt (L - 1) u) L ∩ _).Nonempty
      rw [← h1', ← h2']
      exact hmeet
    change foOsc s q1 q2 φ.toFun ≤ _
    rw [h1', h2', ← ENNReal.ofReal_toReal (hfin u huP)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hβ]
    refine Real.le_sqrt_of_sq_le ?_
    rw [ho]
    exact Finset.single_le_sum
      (f := fun u ↦ (foOsc s (xV + latticePt (L - 1) u) L φ.toFun).toReal ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.2 ⟨huP, hm⟩)
  have hcount : ∀ u ∈ P, (Z.filter fun z ↦ Meets z u).card ≤ 48 ^ d := fun u _ ↦ by
    have h := foShell_ncard_meets_le hLk xV (xV + latticePt (L - 1) u)
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard (fun z hz ↦ ?_) h.2).trans h.1
    have hm := (Finset.mem_filter.1 hz).2
    rw [hMeets] at hm
    exact hm
  have hsum : ∑ z ∈ Z, β z ^ 2 ≤ 48 ^ d * ∑ u ∈ P, o u ^ 2 := by
    simp only [hβsq, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount u hu) (sq_nonneg _)
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = (foBbar s xV mV k φ.toFun).toReal := ⟨_, rfl⟩
  have hNk : (0 : ℝ) < (foCentres d k mV).ncard := by exact_mod_cast foShell_ncard_pos (d := d) hk
  have hNL : (0 : ℝ) < (foCentres d L mV).ncard := by
    exact_mod_cast foShell_ncard_pos (d := d) hLmV
  have hBbsq : ∑ u ∈ P, o u ^ 2 = (foCentres d L mV).ncard * Bb ^ 2 := by
    have h : Bb ^ 2 = (∑ u ∈ P, o u ^ 2) / (foCentres d L mV).ncard := by
      rw [hBb, foBbar, ← hL, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
        finsum_mem_eq_finite_toFinset_sum _ hPfin, ← hP, ENNReal.toReal_div,
        ENNReal.toReal_natCast,
        ENNReal.toReal_sum fun u hu ↦ ENNReal.pow_ne_top (hfin u hu), ho]
      simp only [ENNReal.toReal_pow]
    rw [h, mul_div_cancel₀ _ hNL.ne']
  have hcard : ((foCentres d L mV).ncard : ℝ) ≤ 3 ^ d * (foCentres d k mV).ncard := by
    exact_mod_cast foShell_ncard_le (d := d) hk hkL hLmV
  refine ⟨β, hβ0, hosc, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hZfin, ← hZ, ← hBb, div_le_iff₀ hNk]
  refine hsum.trans ?_
  rw [hBbsq]
  have e : ((12 : ℝ) ^ d) ^ 2 = 48 ^ d * 3 ^ d := by
    rw [← pow_mul, mul_comm d, pow_mul, ← mul_pow]
    norm_num
  rw [mul_pow (12 ^ d : ℝ), e]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (sq_nonneg Bb))
    (by positivity)).trans_eq ?_
  ring

/-- **`l.fo.shell`(b)** (`13:73`, `13:104`): `𝔊^V_k(φ)` has amplitude
`C σ⁻¹ 𝔰_k(V^{[k]}) B̄_φ` at the shell `k` on `V`. -/
theorem fo_shell_forcing_whole (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xV : Vec d) (mV k : ℤ), k ≤ mV → ∀ (φ : H1Function (cube xV mV))
      (j : ShellField d) (σ : ℝ), 0 < σ →
        HasFoAmplitude σ s
          (C * σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube xV mV)) j).toReal *
            (foBbar s xV mV k φ.toFun).toReal)
          xV mV k (partitionForcing j k xV mV φ.toFun) := by
  obtain ⟨Ca, hCa, hloc⟩ := foShell_amplitude_of_local d hs hs2
  refine ⟨Ca * 12 ^ d, by positivity, fun xV mV k hk φ j σ hσ ↦ ?_⟩
  set S := (Root.shellSize 0 k (foNbhd k (cube xV mV)) j).toReal with hSdef
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hS : ∀ p ∈ cube xV mV, Root.shellWeight k j p ≤ S :=
    (AnomalousScaling.TwoLevel.chain_shellSize_enlarged k j (AnomalousScaling.TwoLevel.isBox_cube xV mV).isBounded).2
  obtain ⟨β, hβ0, hosc, hmean⟩ := foShell_local_bounds d hs hs2 xV mV k hk φ
  have h := hloc σ hσ xV mV k hk φ.toFun φ.memL2 j xV mV subset_rfl hk S hS0 hS β hβ0 hosc
    (12 ^ d * (foBbar s xV mV k φ.toFun).toReal)
    (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hmean
  have e : Ca * σ⁻¹ * S * (12 ^ d * (foBbar s xV mV k φ.toFun).toReal) =
      Ca * 12 ^ d * σ⁻¹ * S * (foBbar s xV mV k φ.toFun).toReal := by ring
  rwa [e] at h

end AnomalousScaling.FirstOrder
