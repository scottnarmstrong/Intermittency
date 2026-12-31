module

public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Interfaces.WeightedMoments
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
import AnomalousScaling.SecondOrder.Crude.Origin
import AnomalousScaling.SecondOrder.Crude.Translate
import AnomalousScaling.SecondOrder.Window.Moments
import AnomalousScaling.SecondOrder.Window.Exponential
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Observations

/-!
# The crude bound at the intermediate steps of the chain

AZ Lemma l.so.crude(b) (`sections/11-second-order.tex:145`, proof `11:160-168`): for
`2 ≤ s < top`, `E ⨍_{i,y} e^{2p|T_s|} |r_{s,y}|^p ≤ (C √(pγ))^p S_p(L_{s-1})`, conditional on
Theorem t.two.level(a) and weighted moments (b). Stationarity moves each window of the step to the
child of the two-level configuration at the origin with scales `(L_{s-2}, L_{s-1}, L_s)`, where
Lemma l.so.window applies.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

/-- An average of functions each with integral at most `B` has integral at most `B`. -/
private theorem so_lintegral_average {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype X] [Nonempty X] (G : X → Ω → ℝ) (hG : ∀ x ω, 0 ≤ G x ω)
    (hm : ∀ x, AEMeasurable (G x) μ) {B : ℝ≥0∞} (h : ∀ x, ∫⁻ ω, ENNReal.ofReal (G x ω) ∂μ ≤ B) :
    ∫⁻ ω, ENNReal.ofReal ((∑ x, G x ω) / Fintype.card X) ∂μ ≤ B := by
  have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have he : ∀ ω, ENNReal.ofReal ((∑ x, G x ω) / Fintype.card X) =
      (∑ x, ENNReal.ofReal (G x ω)) * (Fintype.card X : ℝ≥0∞)⁻¹ := fun ω ↦ by
    rw [ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hG x ω,
      ENNReal.ofReal_natCast, div_eq_mul_inv]
  have hN0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [he]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hN0),
    lintegral_finsetSum' _ fun x _ ↦ (hm x).ennreal_ofReal]
  refine (mul_le_mul' (Finset.sum_le_sum fun x _ ↦ h x) le_rfl).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card X : ℝ≥0∞),
    mul_assoc, ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _), mul_one]

/-- The marked scales `m_0, …, m_a` of a residue make a root of the window of scale `m_a`. -/
theorem so_marked_root [NeZero d] {n : ℤ} {h r a Nstar : ℕ} {V : Window d} {cV : ℤ}
    (hV : V.scale = residueScale n h r a) (hc : V.scale ≤ cV)
    (hc' : cV ≤ V.scale + Nstar * h) :
    ∃ T : Finset ℤ, IsAdapted n h r a T ∧ IsRoot h Nstar V cV T := by
  have ht (x : ℕ) (hx : x ≤ a) : residueScale n h r x ∈
      (Finset.range (a + 1)).image (fun x : ℕ ↦ residueScale n h r x) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  refine ⟨_, ⟨fun x _ hx ↦ ht x hx, fun _ ↦ ht 0 (Nat.zero_le _)⟩, hc, hc',
    hV ▸ ht a le_rfl, fun s hs t htm hst ↦ ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp htm
  have hij : (i : ℤ) - j ≠ 0 := fun he ↦ hst (by rw [sub_eq_zero.mp he])
  rw [show residueScale n h r i - residueScale n h r j = ((i : ℤ) - j) * h by
    unfold residueScale; ring, abs_mul, abs_of_nonneg (Int.natCast_nonneg h)]
  exact le_mul_of_one_le_left (Int.natCast_nonneg h) (Int.one_le_abs hij)

/-- **AZ Lemma l.so.crude(b)** (`11:145`): for every `2 ≤ s < top`,
`E ⨍_{i,y} e^{2p|T_s|} |r_{s,y}|^p ≤ (C √(pγ))^p S_p(L_{s-1})`. Conditional on Theorem
t.two.level(a) and weighted moments (b). -/
theorem so_crude_level_of_order (a : ℝ) (ha : 1 ≤ a) (hA : Interfaces.TwoLevelAFrom a)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    ∀ s : ℕ, 2 ≤ s → s < soTop n L' (J * blockLength κ M.gamma) →
    ∀ (hk : n + 2 ≤ soScale n L' L (J * blockLength κ M.gamma) (s - 1))
      (hkl : soScale n L' L (J * blockLength κ M.gamma) (s - 1) ≤
        soScale n L' L (J * blockLength κ M.gamma) s),
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg
          fun (_ : pairIndex d n L' L m) y ↦
            Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl y.1 ω)) *
              vecNorm (soRem M hk hkl e' y.1 ω) ^ p) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * Real.sqrt (p * γ)) ^ p) *
          structureFunction M n e e' p (soScale n L' L (J * blockLength κ M.gamma) (s - 1)) := by
  obtain ⟨Cδ, cb, hCδ, hcb, hwin⟩ := window_moments_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨JE, hE⟩ := window_exponential_moments_of_one_le d hd cstar hcstar κ hκ
  refine ⟨max JE 1, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨Nstar, hNstar⟩ : ∃ N : ℕ, N = j + 3 * J + 3 := ⟨_, rfl⟩
  obtain ⟨sf, hsf⟩ : ∃ s : ℝ, s = (128 * (Nstar : ℝ))⁻¹ := ⟨_, rfl⟩
  have hsf0 : 0 < sf := by
    have : (0 : ℝ) < Nstar := Nat.cast_pos.2 (by omega)
    rw [hsf]
    positivity
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℝ, s = min (1 / 32) (sf / 8) / 2 := ⟨_, rfl⟩
  have hmin : (0 : ℝ) < min (1 / 32) (sf / 8) := lt_min (by norm_num) (by linarith only [hsf0])
  have hs₀0 : 0 < s₀ := by rw [hs₀]; linarith only [hmin]
  have hs₀m : s₀ < min (1 / 32) (sf / 8) := by rw [hs₀]; linarith only [hmin]
  obtain ⟨ε₀, δcnt, CX, hε, hδ, hCX, hreg⟩ := Prelim.exists_isRegularityTriple d hd hcstar.1
  obtain ⟨Ew, hwin⟩ := hwin Cδ le_rfl cb ⟨hcb.1, le_rfl⟩ ε₀ δcnt CX hε hδ hCX Nstar 16 s₀
    (by omega) ⟨hs₀0, hs₀m.le.trans (min_le_left _ _)⟩ 0
  obtain ⟨Ea, hA⟩ := hA d hd cstar κ hcstar hκ Cδ hCδ cb hcb ε₀ δcnt CX hε hδ hCX hreg J₀ Nstar
    32 sf s₀ le_rfl hsf0 hsf.le hs₀0 hs₀m
  obtain ⟨Es, hEs⟩ : ∃ E : ℝ, E = max Ew Ea := ⟨_, rfl⟩
  have hlog : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((Es + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))
    (max (4 * max (Es * κ / Real.log 3 + 20) (Es / Real.log 3 + 2)) 1))
  simp only [max_lt_iff (a := (Es + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3)),
    max_lt_iff (b := (1 : ℝ))] at hN
  obtain ⟨hN1, hN2, hN3⟩ := hN
  have hN1' : Es + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 := by
    rw [mul_assoc, ← div_lt_iff₀ (mul_pos hs₀0 hlog)]
    exact hN1
  have hN2' : max (Es * κ / Real.log 3 + 20) (Es / Real.log 3 + 2) < (N : ℝ) / 4 := by
    linarith only [hN2]
  have hNn : 1 ≤ N := by exact_mod_cast hN3.le
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2 ^ 12 * N + 8 := ⟨_, rfl⟩
  obtain ⟨Cfr, -, hwin⟩ := hwin Es N D (hEs ▸ le_max_left _ _) hN1' hN2' (by omega)
  obtain ⟨Cta, -, hA⟩ := hA Es N D (hEs ▸ le_max_right _ _) hN1' hN2' (by omega)
  obtain ⟨CW, cW, hCW, hcW, hwin⟩ := hwin (max Cfr Cta) (le_max_left _ _)
  obtain ⟨CA, cA, hCA, hcA, hA⟩ := hA (max Cfr Cta) (le_max_right _ _)
  obtain ⟨CE, cE, hCE, hcE, hE⟩ := hE J j J₀ ((le_max_left _ _).trans hJ) hj hJ₀ D
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨CW * (d * CE) * CA, min cW (min cA cE), one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCW (one_le_mul_of_one_le_of_one_le hd1 hCE)) hCA,
    ⟨lt_min hcW.1 (lt_min hcA.1 hcE.1), (min_le_left _ _).trans hcW.2⟩, fun c hc ↦ ?_⟩
  have hcm := hc.2
  simp only [le_min_iff] at hcm
  obtain ⟨gW, hgW, hwin⟩ := hwin c ⟨hc.1, hcm.1⟩
  obtain ⟨gA, hgA, hA⟩ := hA c ⟨hc.1, hcm.2.1⟩
  obtain ⟨gE, hgE, hE⟩ := hE c ⟨hc.1, hcm.2.2⟩
  refine ⟨min gW (min gA gE), ⟨lt_min hgW.1 (lt_min hgA.1 hgE.1), (min_le_left _ _).trans hgW.2⟩,
    ?_⟩
  intro γ p hr M hM hrot n e e' he he' r b hb hH m L L' hm hL hL' s hs2 hst
  have hγm := hr.2.1
  simp only [le_min_iff] at hγm
  have hp : 1 ≤ p := ha.trans hr.2.2.1
  have hrW : (γ, p) ∈ pressureRange κ c gW := ⟨hr.1, hγm.1, hp, hr.2.2.2⟩
  have hrA : (γ, p) ∈ Second.orderRange a κ c gA := ⟨hr.1, hγm.2.1, hr.2.2⟩
  have hrE : (γ, p) ∈ pressureRange κ c gE := ⟨hr.1, hγm.2.2, hp, hr.2.2.2⟩
  have hp0 : 0 < p := by linarith only [hp]
  have hMγ : M.gamma = γ := hM.1
  have hrr := r.2
  have hh0 : 0 < blockLength κ M.gamma := by omega
  have hh : ((blockLength κ M.gamma).toNat : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg hh0.le
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = J * blockLength κ M.gamma := ⟨_, rfl⟩
  rw [← hw] at hst ⊢
  have hw0 : 0 < w := hw ▸ mul_pos (by omega : (0 : ℤ) < J) hh0
  have hwL : w ≤ L' - (n + 2) := by
    have := mul_le_mul_of_nonneg_right (show (J : ℤ) ≤ (b : ℤ) - 1 - j by omega) hh0.le
    rw [hL', residueScale, hw]
    omega
  have hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m := by
    have h1 := mul_le_mul_of_nonneg_right (show (b : ℤ) - 1 - j ≤ (b : ℤ) - 1 by omega) hh0.le
    have h2 := mul_le_mul_of_nonneg_right (show (b : ℤ) - 1 ≤ b by omega) hh0.le
    refine ⟨by omega, ?_, ?_⟩
    · rw [hL', hL, residueScale, residueScale]
      omega
    · rw [hL, hm, residueScale, residueScale]
      omega
  have hres : ∀ t : ℕ, 1 ≤ t → t < soTop n L' w → ∃ a : ℕ, a ≤ b - 1 ∧
      soScale n L' L w t = residueScale n (blockLength κ M.gamma) r a := by
    intro t ht ht'
    have h := soScale_eq_residueScale (n := n) (h := (blockLength κ M.gamma).toNat) (r := r.1)
      (b := b) (j := j) (J := J) r.2 hJ1 (by omega) (L' := L') (L := L)
      (by rw [hh]; exact hL') (s := t) ht (by rw [hh, ← hw]; exact ht')
    rwa [hh, ← hw] at h
  -- the three scales of the step
  have hkk : soScale n L' L w s = soScale n L' L w (s - 1) + w := soScale_sub hs2 hst
  obtain ⟨a, ha, hka⟩ := hres (s - 1) (by omega) (by omega)
  have hk0 : n + 2 ≤ soScale n L' L w (s - 2) ∧
      soScale n L' L w (s - 2) + w ≤ soScale n L' L w (s - 1) ∧
      soScale n L' L w (s - 1) < soScale n L' L w (s - 2) + 2 * w := by
    by_cases h2 : s = 2
    · subst h2
      have h1 := soScale_one (L := L) hw0 hwL
      rw [show 2 - 2 = 0 from rfl, show 2 - 1 = 1 from rfl, soScale_zero]
      exact ⟨le_rfl, h1⟩
    · obtain ⟨a', -, ha'⟩ := hres (s - 2) (by omega) (by omega)
      have h := soScale_sub (n := n) (L' := L') (L := L) (w := w) (s := s - 1) (by omega)
        (by omega)
      rw [show s - 1 - 1 = s - 2 by omega] at h
      refine ⟨?_, h.symm.le, by omega⟩
      have := mul_nonneg (Int.natCast_nonneg a') hh0.le
      rw [ha', residueScale]
      omega
  obtain ⟨k0, hk0e⟩ : ∃ x : ℤ, x = soScale n L' L w (s - 2) := ⟨_, rfl⟩
  rw [← hk0e] at hk0
  generalize soScale n L' L w (s - 1) = k at hkk hka hk0 ⊢
  generalize soScale n L' L w s = l at hkk ⊢
  intro hk hkl
  have hJh : blockLength κ M.gamma ≤ w :=
    hw ▸ le_mul_of_one_le_left hh0.le (by exact_mod_cast hJ1)
  have hJ0w : 2 * w ≤ J₀ * blockLength κ M.gamma := by
    have := mul_le_mul_of_nonneg_right (show 2 * (J : ℤ) ≤ J₀ by omega) hh0.le
    rwa [mul_assoc, ← hw] at this
  have hNw : 3 * w ≤ Nstar * blockLength κ M.gamma := by
    have := mul_le_mul_of_nonneg_right (show 3 * (J : ℤ) ≤ Nstar by omega) hh0.le
    rwa [mul_assoc, ← hw] at this
  have hsc : IsTwoScales n (blockLength κ M.gamma).toNat J₀ Nstar 0 k0 k l := by
    unfold IsTwoScales
    rw [hh, Nat.cast_zero, sub_zero]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, Or.inl rfl, hk0.1,
      by omega⟩
  -- reduction to the child at the origin
  have hkm : k ≤ m := by
    have := mul_le_mul_of_nonneg_right (show (a : ℤ) ≤ b by omega) hh0.le
    rw [hka, hm, residueScale, residueScale]
    omega
  have hnk : n ≤ k - 2 := by omega
  let : Fintype (subcubeIndex d n (k - 2) (m - 2)) :=
    @Fintype.ofFinite _ (((AnomalousScaling.finite_cellIndex d n (m - 2)).subset
      fun _ h ↦ h.2).to_subtype)
  let : Fintype (cellIndex d n (k - 2)) := (AnomalousScaling.finite_cellIndex d n (k - 2)).fintype
  let : Fintype (cellIndex d n (m - 2)) := (AnomalousScaling.finite_cellIndex d n (m - 2)).fintype
  have : Nonempty (cellIndex d n (k - 2)) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n _⟩⟩
  have : Nonempty (subcubeIndex d n (k - 2) (m - 2)) :=
    ⟨⟨0, fun _ ↦ dvd_zero _, Proof.recurrence_zero_mem_cellIndex d n _⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ, G = fun y ω ↦
      Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl y ω)) *
        vecNorm (soRem M hk hkl e' y ω) ^ p := ⟨_, rfl⟩
  have hG0 : ∀ y ω, 0 ≤ G y ω := fun y ω ↦ by
    rw [hG]
    exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (vecNorm_nonneg _) _)
  have hGm : ∀ y, AEMeasurable (G y) M.P.toMeasure := fun y ↦ by
    rw [hG]
    exact so_aemeasurable_term M hk hkl e' y p
  have havg : ∀ ω, pairCellAvg (fun (_ : pairIndex d n L' L m) y ↦ G y.1 ω) =
      (∑ x : subcubeIndex d n (k - 2) (m - 2),
        (∑ u : cellIndex d n (k - 2), G (x.1 + u.1) ω) /
          Fintype.card (cellIndex d n (k - 2))) /
        Fintype.card (subcubeIndex d n (k - 2) (m - 2)) := by
    intro ω
    have h1 := Proof.pairCellAvg_reindex hs (fun y : cellIndex d n (m - 2) ↦ G y.1 ω)
    simp only [Proof.pairCellEquiv_apply_val] at h1
    let E := Proof.blockCellEquiv (d := d) (n := n) (k := k - 2) (l := m - 2) hnk (by omega)
    rw [h1, cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
      ← E.sum_comp, Fintype.sum_prod_type, ← Fintype.card_congr E, Fintype.card_prod,
      ← Finset.sum_div, div_div, Nat.cast_mul, mul_comm]
    simp only [E, Proof.blockCellEquiv_apply_val]
  have hGe : ∀ y ω, Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl y ω)) *
      vecNorm (soRem M hk hkl e' y ω) ^ p = G y ω := fun y ω ↦ by rw [hG]
  simp only [hGe, havg]
  refine so_lintegral_average _ (fun x ω ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ hG0 _ _)
    (Nat.cast_nonneg _)) (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [div_eq_mul_inv]
    exact (Finset.aemeasurable_fun_sum _ fun u _ ↦ hGm _).mul_const _
  -- stationarity
  obtain ⟨z, hz⟩ : ∃ z : Fin d → ℤ, z = soCentre n l x.1 := ⟨_, rfl⟩
  have hzd : ∀ i, (3 : ℤ) ^ (l - 2 - n).toNat ∣ z i := fun i ↦ hz ▸ soCentre_dvd n l x.1 i
  have hxk : soCentre n k x.1 = x.1 :=
    soCentre_eq hk x.2.1 (by rw [sub_self]; exact Proof.recurrence_zero_mem_cellIndex d n _)
  have hav : x.1 - z ∈ subcubeIndex d n (k - 2) (l - 2) := by
    have h := soCentre_sub_mem hk hkl x.1
    rwa [hxk, ← hz] at h
  obtain ⟨F, hF⟩ : ∃ F : (ℤ → ShellField d) → ℝ, F = fun η ↦
      (∑ u : cellIndex d n (k - 2), G (x.1 - z + u.1) η) /
        Fintype.card (cellIndex d n (k - 2)) := ⟨_, rfl⟩
  have hshift : ∀ ω, (∑ u : cellIndex d n (k - 2), G (x.1 + u.1) ω) /
      Fintype.card (cellIndex d n (k - 2)) = F (envPull 1 (latticePt n z) ω) := fun ω ↦ by
    rw [hF]
    refine congrArg (· / _) (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [show x.1 + u.1 = z + (x.1 - z + u.1) by abel, hG]
    dsimp only
    rw [soFresh_translate M hk hkl hzd, soRem_translate M hk hkl hzd]
  have hmp : MeasurePreserving (envPull (d := d) 1 (latticePt n z)) M.P.toMeasure
      M.P.toMeasure := ⟨measurable_envPull _ _, map_envPull M hrot (one_mem _) _⟩
  have hFm : AEMeasurable F M.P.toMeasure := by
    rw [hF]
    simp only [div_eq_mul_inv]
    exact (Finset.aemeasurable_fun_sum _ fun u _ ↦ hGm _).mul_const _
  simp only [hshift]
  rw [← lintegral_map' (f := fun η ↦ ENNReal.ofReal (F η))
    (hmp.map_eq.symm ▸ hFm.ennreal_ofReal) hmp.measurable.aemeasurable, hmp.map_eq, hF, hG]
  -- the two-level configuration at the origin
  have hzero : (0 : Fin d → ℤ) ∈ cellIndex d n (k0 - 2) :=
    Proof.recurrence_zero_mem_cellIndex d n _
  let i : pairIndex d n k0 k l := ⟨(x.1 - z, x.1 - z), hav, by
    rw [sub_self]
    exact ⟨fun _ ↦ dvd_zero _, Proof.recurrence_zero_mem_cellIndex d n _⟩⟩
  have hv : i.1.2 - i.1.2 ∈ subcubeIndex d n (k0 - (0 : ℕ) - 2) (k0 - 2) := by
    rw [sub_self, Nat.cast_zero, sub_zero]
    exact ⟨fun _ ↦ dvd_zero _, hzero⟩
  have hdata := hA γ p hrA M hM hrot n 0 k0 k l hsc i i.1.2 hv
  obtain ⟨⟨Y₁, 𝔇, Y₀, Yosc, hY1, -, -, -, hae⟩, -⟩ := hdata
  have hVk : (childWindow hsc.order i).scale = residueScale n (blockLength κ M.gamma) r a := hka
  have hVk' : (childWindow hsc.order i).scale =
      residueScale n ((blockLength κ M.gamma).toNat : ℤ) r a := by rw [hh]; exact hVk
  have hNw' : l ≤ k + Nstar * ((blockLength κ M.gamma).toNat : ℤ) := by rw [hh]; omega
  obtain ⟨T, hT, hroot⟩ := so_marked_root hVk' (show k ≤ l from hkl) hNw'
  obtain ⟨-, ι, _, E, hEa, -, hEn⟩ := hY1.2 T hroot
  have hmono : AlmostMonotone M n e e' p κ r 2 a := fun u v huv hv' ↦ hH u v huv (hv'.trans ha)
  have hmom := hwin γ p hrW M hM hrot n e e' he he' r a hmono (childWindow hsc.order i) hVk hk
    rfl (childWindow hsc.order i).centre_mem T l hT hroot ι Y₁ E hEa
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * (16 * ((D : ℝ) + 3)) * p := ⟨_, rfl⟩
  rw [← hq] at hmom
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hD0]) (by linarith only [hp])
  have hEn' : E.norm CX (radiusProfile (max Cfr Cta) p M.gamma
      (rStar cb cstar M.gamma (blockLength κ M.gamma).toNat)) (ENNReal.ofReal q) ≤
        ENNReal.ofReal (CA * Real.sqrt (p * γ)) := by
    refine (hEn _).trans (le_of_eq (ite_eq_left ⟨ENNReal.ofReal_le_ofReal ?_,
      ENNReal.ofReal_le_ofReal ?_⟩))
    · rw [hq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hD0]) hp0.le
    · rw [hq]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hp0.le
      have : (1 : ℝ) ≤ N := by exact_mod_cast hNn
      linarith only [this]
  -- the weight
  have hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * q *
      matrixOperatorNorm (blockFresh M hsc.order i ω))) ∂M.P.toMeasure ≤ ENNReal.ofReal CE := by
    let io : pairIndex d n L' L m :=
      ⟨(0, 0), ⟨fun _ ↦ dvd_zero _, Proof.recurrence_zero_mem_cellIndex d n _⟩, by
        rw [sub_self]
        exact ⟨fun _ ↦ dvd_zero _, Proof.recurrence_zero_mem_cellIndex d n _⟩⟩
    have hg1 : 1 ≤ (l - k).toNat := by omega
    have hgJ : ((l - k).toNat : ℤ) ≤ J₀ * blockLength κ γ := by
      rw [← hMγ]
      omega
    refine le_trans (le_add_left le_rfl) (hE γ p hrE M hM hrot n e e' he he' r b hb hH
      m L L' hm hL hL' hs io l (latticePt n 0) (l - k).toNat hg1 hgJ _
      (subcube_subset_cube (x := 0) (by omega) hsc.order.2.2 (by simpa using i.2.1))
      (2 * q) ⟨by linarith only [hq1], ?_⟩)
    rw [hq]
    have : 0 ≤ (16 * ((D : ℝ) + 3)) * p := by positivity
    linarith only [this]
  have hweight := so_weight M hsc.order i hq1 hCE hexp
  have hfinal := so_origin M hsc.order i Cδ Y₁ e' hp0 (q := ENNReal.ofReal q)
    (B := ENNReal.ofReal CW * ENNReal.ofReal (CA * Real.sqrt (p * γ)))
    (S := structureFunction M n e e' p k) (A := ENNReal.ofReal (d * CE))
    (hae.mono fun ω h ξ ↦ (h ξ).1) (fun φ g hφ hsz v hv X hX ↦ by
      refine (hmom φ g hφ hsz v hv X hX).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow ?_ hp0.le) le_rfl)
      rw [mul_comm (ENNReal.ofReal CW), mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hEn')) hweight.1 hweight.2
  refine hfinal.trans_eq ?_
  have hCW0 : 0 ≤ CW := zero_le_one.trans hCW
  have hCA0 : 0 ≤ CA := zero_le_one.trans hCA
  have hdCE : 0 ≤ (d : ℝ) * CE := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hCE)
  rw [← ENNReal.ofReal_mul hCW0, ← ENNReal.ofReal_mul hdCE,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hdCE (mul_nonneg hCW0
      (mul_nonneg hCA0 (Real.sqrt_nonneg _)))) hp0.le]
  congr 3
  ring

/-- **AZ Lemma l.so.crude(b)** (`11:145`): for every `2 ≤ s < top`,
`E ⨍_{i,y} e^{2p|T_s|} |r_{s,y}|^p ≤ (C √(pγ))^p S_p(L_{s-1})`. Conditional on Theorem
t.two.level(a) and weighted moments (b). -/
theorem so_crude_level_of_if (hA : AnomalousScaling.Interfaces.TwoLevelAStmt)
    (hW : AnomalousScaling.Interfaces.WeightedMomentsBStmt)
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1) →
    L' = residueScale n (blockLength κ M.gamma) r ((b : ℤ) - 1 - j) →
    ∀ s : ℕ, 2 ≤ s → s < soTop n L' (J * blockLength κ M.gamma) →
    ∀ (hk : n + 2 ≤ soScale n L' L (J * blockLength κ M.gamma) (s - 1))
      (hkl : soScale n L' L (J * blockLength κ M.gamma) (s - 1) ≤
        soScale n L' L (J * blockLength κ M.gamma) s),
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg
          fun (_ : pairIndex d n L' L m) y ↦
            Real.exp (2 * p * matrixOperatorNorm (soFresh M hk hkl y.1 ω)) *
              vecNorm (soRem M hk hkl e' y.1 ω) ^ p) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * Real.sqrt (p * γ)) ^ p) *
          structureFunction M n e e' p (soScale n L' L (J * blockLength κ M.gamma) (s - 1)) := by
  have _ := hW
  exact so_crude_level_of_order 2 (by norm_num) hA d hd cstar κ hcstar hκ


end AnomalousScaling.SecondOrder
