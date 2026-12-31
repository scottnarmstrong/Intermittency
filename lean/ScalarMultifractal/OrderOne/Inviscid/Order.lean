module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Inviscid.Cells.Bound
import ScalarMultifractal.OrderOne.Validity.FaceBound
import ScalarMultifractal.OrderOne.Validity.Main

/-!
# The limit `ν ↓ 0` at a moving order

At a fixed depth `p ↦ log 𝒮⁰_p(N)` is continuous on `(0, ∞)`, and `log 𝒮_q(m; n) → log 𝒮⁰_p(m - n)` as `ν ↓ 0` and
`q → p` together: the convergence is locally uniform in the order. By the face bound the moments of bounded orders are
dominated by one constant, and `q ↦ log 𝒮_q - q log K` is nonincreasing with `K` independent of the viscosity; for
monotone functions, convergence at each point to a continuous limit is locally uniform.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.OrderOne.Inviscid

/-- Functions nonincreasing on `(0, ∞)` which converge at each point to a function continuous at `p` converge jointly. -/
private theorem tendsto_prod_of_antitoneOn {ι : Type*} {F : Filter ι} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {p : ℝ}
    (hp : 0 < p) (hf : ∀ i, AntitoneOn (f i) (Set.Ioi 0)) (hg : ContinuousAt g p)
    (h : ∀ q, 0 < q → Tendsto (f · q) F (𝓝 (g q))) :
    Tendsto (fun x : ι × ℝ ↦ f x.1 x.2) (F ×ˢ 𝓝 p) (𝓝 (g p)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨q, hq, hpq⟩ := (((hg.eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi p ∈ 𝓝[>] p)).exists
    have hq0 : 0 < q := hp.trans hpq
    filter_upwards [((h q hq0).eventually (lt_mem_nhds hq)).prod_mk (Ioo_mem_nhds hp hpq)] with x hx
    exact hx.1.trans_le (hf x.1 hx.2.1 hq0 hx.2.2.le)
  · obtain ⟨q, ⟨hq, hq0⟩, hqp⟩ := ((((hg.eventually (gt_mem_nhds ha)).and (lt_mem_nhds hp)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Iio p ∈ 𝓝[<] p)).exists
    filter_upwards [((h q hq0).eventually (gt_mem_nhds hq)).prod_mk (lt_mem_nhds hqp)] with x hx
    exact (hf x.1 hq0 (hq0.trans hx.2) hx.2.le).trans_lt hx.1

/-- At a fixed depth `p ↦ log 𝒮⁰_p(N)` is continuous on the orders `p > 0`. -/
theorem exists_continuousOn_log_inviscidStructureFn (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        ContinuousOn (fun p : ℝ ↦ Real.log (inviscidStructureFn M e' p N hN).toReal) (Set.Ioi 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, γ1, hγ1, HB⟩ := Validity.exists_inviscidStructureFn_face_bound d hd cstar hcstar
  obtain ⟨γ2, hγ2, HV⟩ := Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min hγ1 hγ2, fun γ hγ hle M hM hrot e' he N hN p hp ↦
    ContinuousAt.continuousWithinAt ?_⟩
  rw [Set.mem_Ioi] at hp
  have hV := fun q hq ↦ (HV γ hγ (hle.trans (min_le_right _ _)) M hM hrot e' he q hq).2 N hN
  have hB := (HB γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he N hN).1
  have := (finite_cellIndex d (-N) (-2)).fintype
  have hS : ContinuousAt (fun q : ℝ ↦ inviscidStructureFn M e' q N hN) p := by
    unfold inviscidStructureFn
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun _ ↦ ENNReal.ofReal (max 1 (C * (3 : ℝ) ^ N) ^ (p + 1))) ?_ ?_ (by simp) (.of_forall fun ω ↦ ?_)
    · filter_upwards [lt_mem_nhds hp] with q hq using (hV q hq).1
    · filter_upwards [Ioo_mem_nhds hp (lt_add_one p)] with q hq
      filter_upwards [hB] with ω hω
      refine ENNReal.ofReal_le_ofReal (ivcells_cellAvg_le (by positivity) fun y ↦ ?_)
      exact (Real.rpow_le_rpow (Book.Ch02.vecNorm_nonneg _) ((hω y).trans (le_max_right _ _)) hq.1.le).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hq.2.le)
    · simp only [cellAvg, finsum_eq_sum_of_fintype]
      exact ENNReal.tendsto_ofReal ((tendsto_finsetSum _ fun y _ ↦
        Real.continuousAt_const_rpow' hp.ne').div_const _)
  obtain ⟨-, h0, htop⟩ := hV p hp
  exact ((ENNReal.tendsto_toReal htop.ne).comp hS).log (ENNReal.toReal_pos h0.ne' htop.ne).ne'

/-- **The limit `ν ↓ 0` at a moving order.** At fixed scales `m ≥ n + 2` and for every `p > 0`,
`log 𝒮_q(m; n) → log 𝒮⁰_p(m - n)` as `ν ↓ 0` and `q → p`. -/
theorem exists_tendsto_log_structureFn_order (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 0 < p → ∀ (m n : ℤ) (hm : n + 2 ≤ m),
        Tendsto (fun x : {v : ℝ // 0 < v} × ℝ ↦
          Real.log (structureFn { M with nu := x.1.1, nu_pos := x.1.2 } e' x.2 m n hm).toReal)
          (comap Subtype.val (𝓝[>] 0) ×ˢ 𝓝 p)
          (𝓝 (Real.log (inviscidStructureFn M e' p (m - n) (by omega)).toReal)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, HB⟩ := Validity.exists_structureFn_face_bound d
  obtain ⟨γ1, hγ1, HV⟩ := Validity.exists_structureFn_valid d hd cstar hcstar
  obtain ⟨γ2, hγ2, HL⟩ := Validity.exists_tendsto_log_structureFn d hd cstar hcstar
  obtain ⟨γ3, hγ3, HC⟩ := exists_continuousOn_log_inviscidStructureFn d hd cstar hcstar
  refine ⟨min γ1 (min γ2 γ3), lt_min hγ1 (lt_min hγ2 hγ3), fun γ hγ hle M hM hrot e' he p hp m n hm ↦ ?_⟩
  have hle1 := hle.trans (min_le_left _ _)
  have hle2 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  set K : ℝ := C * (3 : ℝ) ^ (m - n) with hK
  have hK0 : 0 < K := by positivity
  let f (ν : {v : ℝ // 0 < v}) (q : ℝ) : ℝ :=
    Real.log (structureFn { M with nu := ν.1, nu_pos := ν.2 } e' q m n hm).toReal - q * Real.log K
  have hf (ν : {v : ℝ // 0 < v}) : AntitoneOn (f ν) (Set.Ioi 0) := by
    intro q hq r hr hqr
    have hv := fun s hs ↦ (HV γ hγ hle1 { M with nu := ν.1, nu_pos := ν.2 } hM hrot e' he s hs).1 m n hm
    obtain ⟨-, hq0, hqt⟩ := hv q hq
    obtain ⟨-, hr0, hrt⟩ := hv r hr
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqt.ne)
      (((HB { M with nu := ν.1, nu_pos := ν.2 } e' he m n hm).2 q hq).2 r hqr)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    have h := Real.log_le_log (ENNReal.toReal_pos hr0.ne' hrt.ne) h
    rw [Real.log_mul (by positivity) (ENNReal.toReal_pos hq0.ne' hqt.ne).ne', Real.log_rpow hK0] at h
    simp only [f]
    linarith only [h]
  have hcont := (HC γ hγ hle3 M hM hrot e' he (m - n) (by omega)).continuousAt (Ioi_mem_nhds hp)
  have h := tendsto_prod_of_antitoneOn hp hf (hcont.sub (continuousAt_id.mul_const (Real.log K)))
    fun q hq ↦ (HL γ hγ hle2 M hM hrot e' he q hq m n hm).sub_const (q * Real.log K)
  have h' := h.add ((tendsto_snd (f := comap Subtype.val (𝓝[>] (0 : ℝ))) (g := 𝓝 p)).mul_const (Real.log K))
  simpa [f] using h'

end ScalarMultifractal.OrderOne.Inviscid
